module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Series

/-! Reduction of the one-wall expansion to the compensated thermal
kernel on actual lattice bonds. Pointwise control counts repeated
positions. Magnetic preparation is used only at fixed positive separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter MeasureTheory PowerSeries StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Dose.Forest (Dominated Radius exponent exponent_le gain gain_pos roots parents
  volumeFactor volumeFactor_pos)
open Thermal.Dose.Cumulant (corrected)
open scoped Topology

variable {Ω ι : Type*} {l : Filter ι} {B K J n : ℕ} {T : ℕ → ℝ}
  {f : ι → Frame Ω} {a C : ℝ} {X : Observable}

/-- The forest estimate, restricted to lists inside the true annulus.
The vacuum subtraction uses exactly the order J cumulants. -/
def Pointwise (B K : ℕ) (T : ℕ → ℝ) (n J : ℕ) (a C : ℝ) (X : Observable) : Prop :=
  ∀ k (x : Fin k → LatticeBond), (∀ j, x j ∈ bonds B K n) →
    ∃ r : Fin k → ℝ, Radius n J x r ∧
      |∫ σ, corrected (XY.freeState betaChi) T 1 n J x Finset.univ σ * X σ ∂vacuum| ≤
        C ^ k * ∑ s ∈ roots (Fin k) J, ∑ q ∈ parents s,
          Thermal.Dose.Forest.weight n a s q x r

theorem Pointwise.dominated (h : Pointwise B K T n J a C X) (hC : 0 < C) (k : ℕ) :
    Dominated 1 n J a C (Slot.kernel B K T n J X k) := by
  intro x _
  by_cases hx : ∀ j, x j ∈ bonds B K n
  · rw [Slot.kernel_eq _ _ _ _ _ _ _ hx, Fintype.card_fin]
    exact h k x hx
  refine ⟨fun _ => n + 1, fun _ => ⟨by positivity, fun h => by linarith⟩, ?_⟩
  rw [Slot.kernel_zero _ _ _ _ _ _ _ hx, abs_zero]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem Pointwise.coefficient (h : Pointwise B K T n J a C X)
    (hn : Ring.Fits B K n) (hJ : 0 < J) (hC : 0 < C) (ha : 0 < a)
    (he : exponent a J < 3) (k : ℕ) :
    ‖coeff k (series B K T n (Slot.multiplier B K T n J) X)‖ ≤
      majorant (factor 1 J a C) (gain a J) k := by
  rw [Slot.coefficient hn]
  exact mass_bound (h.dominated hC k) (lt_of_lt_of_le (by decide) hn.outer_steps)
    hJ hC ha he

/-- The thermal estimates for a pair of localized sources. All the
readings are in the unperturbed free state. -/
structure Lattice (l : Filter ι) (B K : ℕ) (T : ℕ → ℝ) (n : ι → ℕ) (f : ι → Frame Ω) where
  J : ℕ
  a : ℝ
  C : ℝ
  order : 0 < J
  power : 0 < a
  positive : 0 < C
  margin : exponent a J < 3
  vacuum_bound : ∀ᶠ i in l, Pointwise B K T (n i) J a C 1
  source_bound : ∀ᶠ i in l, Pointwise B K T (n i) J a C (f i).pair.X
  single : Tendsto (fun i => ∫ σ, (f i).pair.X σ ∂vacuum) l (𝓝 0)
  separated : ∀ k, ∀ δ > (0 : ℝ), ∀ η > (0 : ℝ), ∃ D ≥ (0 : ℝ),
    ∀ᶠ i in l, Separated (f i).pair B K T (n i) J k δ D η

/-- Sum over the actual annular heat bonds, discard a diagonal strip at
the requested accuracy, and average the remaining preparations. -/
def Lattice.toSeries {n : ι → ℕ} (h : Lattice l B K T n f)
    (hg : ∀ᶠ i in l, Ring.Fits B K (n i)) : Series l B K T n f where
  A i := Slot.multiplier B K T (n i) h.J
  C := factor 1 h.J h.a h.C
  c := gain h.a h.J
  positive := factor_pos 1 h.positive h.power h.margin
  decay := gain_pos ((exponent_le h.power.le h.J).trans_lt h.margin) h.order
  constant := .of_forall fun _ => Slot.constant _ _ _ _ _
  vacuum_bound := by
    filter_upwards [hg, h.vacuum_bound] with i hi hb
    exact hb.coefficient hi h.order h.positive h.power h.margin
  source_bound := by
    filter_upwards [hg, h.source_bound] with i hi hb
    exact hb.coefficient hi h.order h.positive h.power h.margin
  single := h.single
  prepare := by
    intro k ε hε
    obtain ⟨δ,hδ,hd⟩ := small_near (Fin k) 1 h.order h.positive h.power h.margin (half_pos hε)
    let V := volumeFactor 1 ^ k
    have hv : 0 < V := pow_pos (volumeFactor_pos _) _
    obtain ⟨D,hD,hsep⟩ := h.separated k δ hδ (ε/2/V) (by positivity)
    refine ⟨V ^ 2 * D, ?_⟩
    filter_upwards [hg, h.source_bound, hsep] with i hi hu ho
    have hn : 0 < n i := lt_of_lt_of_le (by decide) hi.outer_steps
    have hp := ho.averaged hi hD (by positivity) (hd (n i) hn _ (hu.dominated h.positive k))
    apply hp.mono
    change V * (ε / 2 / V) + ε / 2 ≤ ε
    rw [mul_div_cancel₀ _ hv.ne', add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
