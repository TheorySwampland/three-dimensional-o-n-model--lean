module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Control

/-! Cyclicity on the original magnetic angles passes to every
interior and rim decomposition. All constants are independent
of the width and the mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State value agrees)

theorem bad_lower (v w : State) {B : ℝ} (hb : 0 ≤ B) :
    B^2 * Domination.mass (Cross.Plane.embed w) (bad v w B) ≤
      Domination.mass (Cross.Plane.embed v) (bad v w B) := by
  have hs : MeasurableSet (bad v w B) := (bad_measured v w B).1
  rw [Domination.mass,Domination.mass,← integral_const_mul]
  refine integral_mono_ae
    ((Lp.memLp (Cross.Plane.embed w)).norm.integrable_sq.integrableOn.const_mul _)
    (Lp.memLp (Cross.Plane.embed v)).norm.integrable_sq.integrableOn ?_
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (agrees v),
    ae_restrict_of_ae (agrees w)] with σ hσ hv hw
  rw [hv,hw,Real.norm_eq_abs,Real.norm_eq_abs,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hb (abs_nonneg _))
    (le_of_lt (show B * |value w σ| < |value v σ| from hσ)) 2

theorem angular (S : Mask h) (hh : 1 ≤ h) (v w : State)
    {C ε : ℝ} (hc : 0 ≤ C)
    (hm : ∀ s : Set (SpinConfiguration 2), MeasurableSet s →
      Domination.mass (Cross.Plane.embed v) s ≤ ε + C * Domination.mass (Cross.Plane.embed w) s)
    (s : Set (Base S)) :
    Domination.mass (rim S hh v) s ≤ 4*ε + 8*C * Domination.mass (rim S hh w) s := by
  let B := Real.sqrt (2*C)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hq : B^2 = 2*C := Real.sq_sqrt (by positivity)
  have ht := measurable_estimate S hh w v (ratio_measured v w B) hb (ratio_le v w hb) s
  rw [ratio_error,hq] at ht
  have hu := bad_lower v w hb
  rw [hq] at hu
  linarith only [ht,hu,hm _ (bad_measured v w B).1]

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {w v : ι → State}
  (S : ∀ i, Mask (d i)) (hd : ∀ i, 1 ≤ d i)

theorem controls (ha : Domination.Controls l (fun i => Cross.Plane.embed (w i))
    (fun i => Cross.Plane.embed (v i))) :
    Domination.Controls l (fun i => rim (S i) (hd i) (w i))
      (fun i => rim (S i) (hd i) (v i)) := by
  intro ε hε
  obtain ⟨C,hc,hm⟩ := ha (ε/4) (by positivity)
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [hm] with i hi
  intro s _
  have ht := angular (S i) (hd i) (v i) (w i) hc hi s
  rwa [show 4 * (ε/4) = ε from by ring] at ht

theorem angular_cyclic (ha : Collar.Cyclic l (fun i => Cross.Plane.embed (w i))
    (fun i => Cross.Plane.embed (v i))) :
    Collar.Cyclic l (fun i => rim (S i) (hd i) (w i))
      (fun i => rim (S i) (hd i) (v i)) :=
  Domination.equivalent.mp (controls S hd (Domination.equivalent.mpr ha))

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
