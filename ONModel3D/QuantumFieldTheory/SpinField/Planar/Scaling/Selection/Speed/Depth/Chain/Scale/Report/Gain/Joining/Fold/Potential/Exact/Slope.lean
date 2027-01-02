module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Use linearity in the distinguished field to gain a power from the ordinary field at each positive order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Filter Finset MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean zeroMean_decays zeroMean_sum zeroMean_mean)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open Actual.Update.Ring (Step input)
open Actual.Update.Power (Form extract weightCost secantCost)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ e b B C c t D E : ℝ} {m d k : ℕ}
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H G U V : Layers A}

theorem estimates (hp : Screen ν η) (m d k : ℕ) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x), (∀ S x, 0 < entries z S x) →
      Step ν hc q z η → Estimate hc hq z d k δ c C := by
  obtain ⟨c,hc,C,hC,ht⟩ := priced hp m d k hk hδ
  refine ⟨c,hc,C,hC,?_⟩
  intro A _ _ _ _ q z K hi hq hz hs D H V hD hH hV
  exact ht hi hq hz (v := (((H,0),(V,0)) : Input A 0)) hs hD hH hV

theorem Estimate.second (h : Estimate hc hq z d k δ c C)
    (hC : 0 < C) (hd : 1 ≤ d) (ht : 0 < t) (ht' : t ≤ 1) (hE : 0 < E)
    (hH : Decays q (input d k) δ t H) (hU : Decays q (input d k) δ E U) :
    Decays z k c (C*t*E) (forward hc hq z d H U) := by
  have hw : Decays q (input d k) δ t ((t/E) • U) := by
    simpa only [abs_of_pos (div_pos ht hE),div_mul_cancel₀ _ hE.ne'] using hU.scale (t/E)
  have hv := (h ht hH hw).scale (E/t)
  have hu : E/t*(t/E) = 1 := by field_simp
  rw [Perturb.forward_smul,smul_smul,hu,one_smul,abs_of_pos (div_pos hE ht)] at hv
  refine hv.mono le_rfl le_rfl ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one ht.le ht' (show d ≠ 0 by omega)) hC.le) hE.le))
  rw [pow_succ]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
