module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Physical

/-! A single physical radius works on the whole vertical route.
An unbounded exterior set is allowed. Its only geometric constraint
here is to miss a lattice cube containing the two terminal points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter
open scoped Topology
open QFTInfra.Foundation QFTInfra.CFT

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {D : ι → Set Site}
    {b c v u w : ℝ}

theorem height_norm (a : ℝ) : ‖height a‖ = |a| := by
  simp [height,norm_smul,axis,Pi.norm_single]

theorem height_dist (a d : ℝ) : dist (height a) (height d) = |a-d| := by
  rw [dist_eq_norm,height,height,← sub_smul]
  exact height_norm _

def corridor (b c : ℝ) : Set ℝ := Set.Icc (c/4-b) 0

def clearance (c : ℝ) : ℝ := min 1 (c/400)

theorem corridor_start (hc : 0 < c) (hb : c ≤ b) :
    corridor b c ∈ 𝓝 (c/2-b) :=
  Icc_mem_nhds (by linarith) (by linarith)

theorem corridor_end (hc : 0 < c) (hb : c ≤ b) : 0 ∈ corridor b c :=
  ⟨by linarith,le_rfl⟩

private theorem outside (hn : Tendsto N l atTop)
    (he : ∀ᶠ i in l, ∀ y ∈ D i, y ∉ box ⌊w*N i⌋₊) :
    ∀ᶠ i in l, ∀ y ∈ D i, w ≤ ‖Analytic.Parallel.scale (N i) y‖ := by
  filter_upwards [hn.eventually (eventually_gt_atTop 0),he] with i hi ho y hy
  have hp : 0 < (N i:ℝ) := by exact_mod_cast hi
  by_contra! hl
  apply ho y hy
  apply Critical.mem_box_norm.mpr
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro j
  have hv := (norm_le_pi_norm (Analytic.Parallel.scale (N i) y) j).trans_lt hl
  rw [Analytic.Parallel.scale,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_lt_iff₀ hp] at hv
  have hm : ((y j).natAbs:ℝ) ≤ w*N i := by simpa using hv.le
  have hm' := Nat.le_floor hm
  simpa [Int.norm_eq_abs] using (Nat.cast_le (α := ℝ)).mpr hm'

theorem corridor_tube (hn : Tendsto N l atTop)
    (hc : 0 < c) (hv : c ≤ v)
    (h₁ : v+c/4 ≤ w) (h₂ : b-v+c/4 ≤ w)
    (he : ∀ᶠ i in l, ∀ y ∈ D i, y ∉ box ⌊w*N i⌋₊) (hu : u ∈ corridor b c) :
    Tube l N D b v u (clearance c) := by
  have hr : 100*clearance c ≤ c/4 := by
    unfold clearance
    linarith [min_le_right (1:ℝ) (c/400)]
  obtain ⟨ha,ha'⟩ := hu
  refine ⟨lt_min one_pos (by positivity),min_le_left ..,?_,?_⟩
  · rw [height_dist]
    exact hr.trans ((show c/4 ≤ b-v+u - -v by linarith).trans (le_abs_self _))
  filter_upwards [outside hn he] with i hi y hy
  have hj (a : ℝ) (ha : |a| + c/4 ≤ w) :
      100*clearance c ≤ dist (Analytic.Parallel.scale (N i) y) (height a) := by
    have hh := norm_sub_norm_le (Analytic.Parallel.scale (N i) y) (height a)
    rw [height_norm] at hh
    rw [dist_eq_norm]
    linarith [hi _ hy]
  constructor
  · apply hj
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  apply hj
  rw [abs_neg,abs_of_pos (by linarith : 0 < v)]
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
