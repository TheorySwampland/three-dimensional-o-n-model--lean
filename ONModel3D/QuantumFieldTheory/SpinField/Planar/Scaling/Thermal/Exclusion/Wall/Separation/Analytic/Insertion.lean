module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Region

/-! For a straight translation in three dimensions the adjugate in
the transported Ward identity has degree at most two. Keep the power
of the motion parameter as an additional index on the separated
stress readings. Its derivative then gives another row with the same
three insertion operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory
open Delete.Exterior.Packing (History Admits Active Centers sites price rate sites_cons
  density_nonneg price_pos)
open Delete.Exterior.Packing renaming Geometry → PackingGeometry, density → cost
open scoped Classical Topology

abbrev Slots (E J : Type*) := List (E × J)
abbrev Coefficients (E J : Type*) := Slots E J → Fin 3 → E → J → ℝ
abbrev Readout (E J : Type*) := Slots E J → ℕ → ℝ → ℝ

variable {E J : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J]
    {ν : Measure E} {c B A δ R t : ℝ} {M : ℕ}
    {K : Coefficients E J} {F : Readout E J} {s : Slots E J} {d : Fin 3} {k : ℕ}

def insertion (K : Coefficients E J) (F : Readout E J) (s : Slots E J)
    (k : ℕ) (d : Fin 3) (t : ℝ) (y : E) :=
  ∑ j, K s d y j * F ((y,j)::s) (k+d.val) t

def speed (ν : Measure E) (K : Coefficients E J) (F : Readout E J)
    (s : Slots E J) (k : ℕ) (t : ℝ) :=
  (k:ℝ) * F s (k-1) t + ∑ d, ∫ y, insertion K F s k d t y ∂ν

def next (F : Readout E J) : Readout E J := fun s k => deriv (F s k)

structure Layer (ν : Measure E) (c r : ℝ) (K : Coefficients E J)
    (F : Readout E J) : Prop where
  measured : ∀ s, History c s → ∀ k d, ∀ t ∈ Metric.ball (0:ℝ) r,
    AEStronglyMeasurable (insertion K F s k d t) ν
  step : ∀ s, History c s → ∀ k, ∀ t ∈ Metric.ball (0:ℝ) r,
    HasDerivAt (F s k) (speed ν K F s k t) t

def cap (c : ℝ) (S : Finset E) (L : ℝ) (y : E) :=
  if Admits c S y then price (insert y S) * L else 0

theorem insertion_le (ha : Active ν c δ s (K s d)) (hc : 0 < c)
    (hA : 0 ≤ A) (hR : 0 ≤ R)
    (h : ∀ y, Admits c (sites s) y → ∀ j,
      ‖F ((y,j)::s) (k+d.val) t‖ ≤ cost A ((y,j)::s) * R) :
    ∀ᵐ y ∂ν, ‖insertion K F s k d t y‖ ≤
      cap c (sites s) (δ * A^((sites s).card+1) * R) y := by
  have he := ha.dominated (G := fun u => F u (k+d.val)) hc hA hR h
  filter_upwards [he] with y hy
  rw [cap]
  split
  · rename_i hh
    exact hy.1 hh
  rename_i hh
  exact (norm_eq_zero.mpr (hy.2 hh)).le

theorem insertion_bound (hg : PackingGeometry ν c B M) (hs : History c s)
    (ha : Active ν c δ s (K s d)) (hm : AEStronglyMeasurable (insertion K F s k d t) ν)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (h : ∀ y, Admits c (sites s) y → ∀ j,
      ‖F ((y,j)::s) (k+d.val) t‖ ≤ cost A ((y,j)::s) * R) :
    Integrable (insertion K F s k d t) ν ∧
      ‖∫ y, insertion K F s k d t y ∂ν‖ ≤
        cost A s * (((sites s).card+1) * (δ*A*rate c B M) * R) := by
  have he := ha.dominated (G := fun u => F u (k+d.val)) hg.positive hA hR h
  have hi := (hg.budget hs).integral hg.positive hg.unit hg.bound
    (show 0 ≤ δ * A^((sites s).card+1) * R by positivity) (hg.overlap _) hm he
  exact ⟨hi.1,hi.2.trans_eq (by unfold cost; ring)⟩

variable [BorelSpace E] [SecondCountableTopology E]

private theorem constant_centers (S : Finset E) : Centers (fun _ : E => S) := by
  induction S using Finset.induction_on with
  | empty => exact Centers.empty
  | insert z _ _ ih => exact ih.adjoin (measurable_const (a := z))

omit [Fintype J] in
theorem cap_integrable (hg : PackingGeometry ν c B M) (hs : History c s)
    {L : ℝ} (hl : 0 ≤ L) : Integrable (cap c (sites s) L) ν := by
  have hc := constant_centers (sites s)
  have hm : Measurable (cap c (sites s) L) :=
    (((hc.adjoin measurable_id).measured).mul_const L).ite (hc.allowed c measurable_id)
      measurable_const
  refine ((hg.budget hs).integral hg.positive hg.unit hg.bound hl
    (hg.overlap _) hm.aestronglyMeasurable (.of_forall fun y => ?_)).1
  refine ⟨fun hy => ?_,fun hy => ite_eq_right hy⟩
  rw [cap,ite_eq_left hy,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (price_pos _).le hl)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
