from pathlib import Path
from io import BytesIO
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter
import subprocess,sys
import fitz
from PIL import Image
base=Path(__file__).resolve().parent
work=base/'tmp'/'pdfs'
folder=base/'output'/'pdf'
work.mkdir(parents=True,exist_ok=True)
folder.mkdir(parents=True,exist_ok=True)
name='paper'
title='Projectively equivalent plane sections and Auerbach’s Scottish Book problem'
if '--compiled' not in sys.argv:
    for _ in range(2):
        subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error','-output-directory=tmp/pdfs',name+'.tex'],cwd=base,stdout=subprocess.DEVNULL,check=True)
src=PdfReader(work/(name+'.pdf'))
out=PdfWriter(clone_from=src)
out.add_metadata({'/Title':title,'/Author':'','/Subject':'Convex geometry | Scottish Book Problem 84'})
for i,p in enumerate(out.pages):
    w,h=float(p.mediabox.width),float(p.mediabox.height)
    buf=BytesIO()
    cv=Canvas(buf,pagesize=(w,h))
    cv.setFillColor(HexColor('#354959'))
    cv.setStrokeColor(HexColor('#a8b7bf'))
    cv.setLineWidth(0.45)
    cv.line(79.4,50,w-79.4,50)
    cv.setFont('Helvetica',8.7)
    cv.drawString(79.4,35,'CONVEX GEOMETRY    /    SCOTTISH BOOK 84')
    cv.drawRightString(w-79.4,35,str(i+1)+'    /    '+str(len(src.pages)))
    cv.save()
    buf.seek(0)
    p.merge_page(PdfReader(buf).pages[0])
outpath=folder/(name+'.pdf')
out.write(outpath)
doc=fitz.open(outpath)
reader=PdfReader(outpath)
assert set(reader.named_destinations)==set(src.named_destinations)
assert all(a.get("page",-1) in range(len(doc)) for p in doc for a in p.get_links() if a.get("nameddest"))
print('Pages',len(doc),'Links',len([a for p in doc for a in p.get_links() if a.get('uri')]))
gallery=Image.new('RGB',(385*len(doc),550),'#EEEEEE')
for i,page in enumerate(doc):
    assert len(reader.pages[i].extract_text())>650
    for b in page.get_text('blocks'):
        assert b[0]>20 and b[2]<page.rect.width-20 and 20<b[1]<b[3]<page.rect.height-20
    path=work/(name+'-page'+str(i+1))
    subprocess.run(['pdftoppm','-f',str(i+1),'-l',str(i+1),'-r','125','-png','-singlefile',str(outpath),str(path)],capture_output=True,check=True)
    image=Image.open(path.with_suffix('.png')).convert('RGB')
    image.thumbnail((382,548),Image.Resampling.LANCZOS)
    gallery.paste(image,(385*i,1))
gallery.save(work/(name+'-check.png'))
