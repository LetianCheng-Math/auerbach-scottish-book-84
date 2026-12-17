import Auerbach.Cone

/-! Passage between homogeneous maps, fractional linear maps and circle coordinates. -/
noncomputable section
open Set Function Topology Filter
namespace Auerbach

abbrev Projector := GLin H
def height (a : Projector) (z : ℂ) : ℝ := ((a : Mat H) (liftPt z)).2
def project (a : Projector) (z : ℂ) : ℂ := (height a z)⁻¹ • ((a : Mat H) (liftPt z)).1

def Carries (a : Projector) (D T : Set ℂ) := (a : Mat H) '' cone D = cone T

variable {a b : Projector} {D T L : Set ℂ}

theorem Carries.inv (c : Carries a D T) : Carries a⁻¹ T D := by
  unfold Carries at *
  rw [← c, inv_image]

theorem Carries.mul (c : Carries a D T) (e : Carries b T L) : Carries (b * a) D L := by
  unfold Carries at *
  rw [Units.val_mul, mul_image, c, e]

theorem Carries.map_mem (c : Carries a D T) {w : H} (hw : w ∈ cone D) :
    (a : Mat H) w ∈ cone T := c ▸ mem_image_of_mem _ hw

theorem Carries.map_boundary (c : Carries a D T) {w : H} (hw : w ∈ frontier (cone D)) :
    (a : Mat H) w ∈ frontier (cone T) := by
  have e : linHomeo a '' cone D = cone T := c
  change linHomeo a w ∈ _
  rw [← e, ← Homeomorph.image_frontier]
  exact mem_image_of_mem _ hw

theorem Carries.pos (c : Carries a D T) (d : Body D) (t : Body T) {z : ℂ} (hz : z ∈ D) :
    0 < height a z := by
  apply t.positive_height (c.map_mem (d.lift_mem.mpr hz))
  intro h
  have e : liftPt z = 0 := (linHomeo a).injective (h.trans (map_zero (a : Mat H)).symm)
  exact one_ne_zero (show (1 : ℝ) = 0 from congrArg Prod.snd e)

theorem scaled_lift (a : Projector) {z : ℂ} (hp : height a z ≠ 0) :
    (a : Mat H) (liftPt z) = height a z • liftPt (project a z) := by
  apply Prod.ext
  · exact (smul_inv_smul₀ hp _).symm
  · change height a z = height a z * 1
    rw [mul_one]

theorem Carries.maps (c : Carries a D T) (d : Body D) (t : Body T) : MapsTo (project a) D T := by
  intro z hz
  have v := c.map_mem (d.lift_mem.mpr hz)
  have hp := c.pos d t hz
  rw [scaled_lift a hp.ne'] at v
  change gauge T (height a z • project a z) ≤ height a z * 1 at v
  rw [gauge_smul_of_nonneg hp.le, smul_eq_mul, mul_le_mul_iff_right₀ hp] at v
  exact (t.mem_iff _).mpr v

theorem Carries.boundary (c : Carries a D T) (d : Body D) (t : Body T) :
    MapsTo (project a) (frontier D) (frontier T) := by
  intro z hz
  have v := c.map_boundary (d.lift_frontier.mpr hz)
  have hp := c.pos d t (d.compact.isClosed.frontier_subset hz)
  rw [scaled_lift a hp.ne', t.cone_frontier] at v
  change gauge T (height a z • project a z) = height a z * 1 at v
  rw [gauge_smul_of_nonneg hp.le, smul_eq_mul] at v
  exact (gauge_eq_one_iff_mem_frontier t.convex t.origin).mp (mul_left_cancel₀ hp.ne' v)

theorem project_mul (b a : Projector) {z : ℂ} (hp : height a z ≠ 0) :
    project (b * a) z = project b (project a z) := by
  have h : ((b * a : Projector) : Mat H) (liftPt z) =
      height a z • (b : Mat H) (liftPt (project a z)) := by
    change (b : Mat H) ((a : Mat H) (liftPt z)) = _
    rw [scaled_lift a hp, map_smul]
  unfold project height
  rw [h]
  change (height a z * height b (project a z))⁻¹ •
    height a z • ((b : Mat H) (liftPt (project a z))).1 = _
  rw [mul_inv_rev, mul_smul, inv_smul_smul₀ hp]
  rfl

theorem project_one (z : ℂ) : project 1 z = z := by
  change (1 : ℝ)⁻¹ • z = z
  simp

theorem Carries.left (c : Carries a D T) (d : Body D) (t : Body T) {z : ℂ} (hz : z ∈ D) :
    project a⁻¹ (project a z) = z := by
  rw [← project_mul a⁻¹ a (c.pos d t hz).ne', inv_mul_cancel, project_one]

def horizontal : ℂ →ₗ[ℝ] H := LinearMap.inl ℝ ℂ ℝ

def topBlock (a : Projector) : ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.fst ℝ ℂ ℝ).comp ((a : Mat H).toLinearMap.comp horizontal)
def bottomBlock (a : Projector) : ℂ →ₗ[ℝ] ℝ :=
  (LinearMap.snd ℝ ℂ ℝ).comp ((a : Mat H).toLinearMap.comp horizontal)

theorem split_lift (a : Projector) (z : ℂ) :
    (a : Mat H) (liftPt z) = (a : Mat H) (liftPt 0) + (a : Mat H) (horizontal z) := by
  rw [← map_add]
  congr 1
  change (z, (1 : ℝ)) = ((0 : ℂ), (1 : ℝ)) + (z, (0 : ℝ))
  simp

theorem height_split (a : Projector) (z : ℂ) : height a z = height a 0 + bottomBlock a z := by
  exact congrArg Prod.snd (split_lift a z)

theorem Carries.symmetry (c : Carries a D D) (d : Body D) : Symmetry D (project a) := by
  refine ⟨c.maps d d, c.boundary d d, ?_, topBlock a, ((a : Mat H) (liftPt 0)).1,
    bottomBlock a, height a 0, fun z hz => ?_⟩
  · intro z hz w hw e
    rw [← c.left d d (d.compact.isClosed.frontier_subset hz), e]
    exact c.left d d (d.compact.isClosed.frontier_subset hw)
  · rw [← height_split]
    refine ⟨c.pos d d hz, ?_⟩
    unfold project
    congr 1
    rw [add_comm]
    exact congrArg Prod.fst (split_lift a z)

end Auerbach
