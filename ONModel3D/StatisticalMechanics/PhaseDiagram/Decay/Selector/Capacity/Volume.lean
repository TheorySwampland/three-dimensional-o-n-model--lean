module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity.Stick
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Riemann
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Room

/-! Riemann sums in the finite cells, including the boundary strips where the
continuous windows taper to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open scoped Classical ENNReal Topology

variable {g D : ℕ} {x : Cell}

/-- The area under the window of one cell in the continuum. -/
def bulk (g : ℕ) (x : Cell) := ∫ y, bump g x y

/-- The corresponding Riemann sum. -/
def fill (D g : ℕ) (x : Cell) (R : ℕ) :=
  ∑ y ∈ box ((4 * D + 1) * R), bump g x (Tensor.point R y) / (R : ℝ) ^ 3

theorem bulk_nonneg (g : ℕ) (x : Cell) : 0 ≤ bulk g x :=
  integral_nonneg (bump_nonneg g x)

theorem fill_nonneg (D g : ℕ) (x : Cell) (R : ℕ) : 0 ≤ fill D g x R :=
  sum_nonneg fun _ _ => div_nonneg (bump_nonneg _ _ _) (by positivity)

theorem tsupport_bump (g : ℕ) (x : Cell) : tsupport (bump g x) ⊆ room g x :=
  closure_minimal (fun _ hy => bump_room hy) (Duration.closed_room g x)

theorem bump_limit (hx : x ∈ cube D g) (y : Space) (hy : ((4 * D + 1 : ℕ) : ℝ) ≤ ‖y‖) :
    bump g x y = 0 := by
  by_contra h
  have h1 := room_norm hx (bump_room h)
  push_cast at hy
  linarith

theorem tendsto_fill (hx : x ∈ cube D g) : Tendsto (fill D g x) atTop (𝓝 (bulk g x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h1 := Tensor.family_sum (F := fun _ => bump g x) (M := 1) (L := 4 * D + 1)
    ((continuous_bump g x).comp continuous_snd) (fun _ y => by
      rw [abs_of_nonneg (bump_nonneg _ _ _)]
      exact bump_le_one _ _ _) (fun _ => bump_limit hx) (isCompact_singleton (x := (0 : Space)))
    continuous_const (I := fun _ => bulk g x) (fun _ _ => rfl) (half_pos hε)
  filter_upwards [h1, eventually_gt_atTop 0] with R hR hr
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hr
  rw [Real.dist_eq, fill, ← sum_div, div_sub' (by positivity : (R : ℝ) ^ 3 ≠ 0),
    abs_div, abs_of_pos (by positivity : 0 < (R : ℝ) ^ 3), div_lt_iff₀ (by positivity)]
  exact (hR 0 rfl).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (by positivity))

theorem parts_self (g : ℕ) (x : Cell) : parts g g x = {x} := by
  ext z
  rw [mem_parts, mem_singleton]
  simp [funext_iff]

/-- The area of the window lies between the cell volume and that volume reduced by
the share of the walls. -/
theorem bulk_bounds (g : ℕ) (x : Cell) :
    side g ^ 3 * (1 - 12 / 2 ^ (g + 3)) ≤ bulk g x ∧ bulk g x ≤ side g ^ 3 := by
  have h1 := parts_le (le_refl g) (fun _ => 1) measurable_const x
  have h2 := parts_ge (le_refl g) (fun _ => 1) measurable_const (M := 1) (fun _ => le_rfl) x
  simp only [parts_self, sum_singleton, mul_one, setLIntegral_const, one_mul, volume_room] at h1 h2
  have hs := side_pos g
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h4
  rw [ENNReal.toReal_ofReal (by positivity)] at h3
  rw [bulk, integral_eq_lintegral_of_nonneg_ae (.of_forall (bump_nonneg g x))
    (continuous_bump g x).aestronglyMeasurable]
  exact ⟨by linarith, h3⟩

theorem fill_le (hx : x ∈ cube D g) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, fill D g x R ≤ (1 + δ) * side g ^ 3 := by
  have hs := side_pos g
  exact (tendsto_fill hx).eventually (ge_mem_nhds ((bulk_bounds g x).2.trans_lt
    (lt_mul_of_one_lt_left (by positivity) (by linarith))))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity
end
