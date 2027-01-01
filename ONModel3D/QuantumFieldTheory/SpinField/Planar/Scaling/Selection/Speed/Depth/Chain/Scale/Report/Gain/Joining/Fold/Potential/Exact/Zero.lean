module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Perturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Center
import Mathlib.Tactic.Abel

/-! A zero bound on the translation primitives leaves only a scalar, which centering removes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Filter Finset Reference
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean zeroMean_sum zeroMean_decays zeroMean_mean)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Physical (Centered)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hh : Homogeneous q} {k : ℕ} {d D : ℝ} {X Y : Hilbert q}

theorem scalar (hq : ∀ S x, 0 < entries q S x) (hk : 1 ≤ k) (hd : 0 < d)
    (h : Shifts hh (2*k) d 0 X) : ∃ c : ℝ, X = c • (Hilbert.tests q).one := by
  obtain ⟨c,b,hb,ht⟩ := h
  have hz (u : ↥(box 1)) : summed q (b u) = 0 := by
    have hw : Source.Bound q k d 0 (summed q (b u)) := ⟨b u,hb u,rfl⟩
    have he := Gauge.norm (by omega : 2 ≤ 2*k) (Residual.norm_bound hq hk hd hw)
    rw [mul_zero] at he
    exact norm_le_zero_iff.mp he
  simp only [hz,map_zero,sub_self,sum_const_zero,add_zero] at ht
  exact ⟨c,ht⟩

theorem unique_center (hx : Centered X) (hy : Centered Y)
    (h : ∃ c : ℝ, X-Y = c • (Hilbert.tests q).one) : X = Y := by
  obtain ⟨c,hc⟩ := h
  unfold Actual.Physical.Centered at hx hy
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  conv_lhs => lhs; rw [hc]
  rw [inner_smul_left,inner_sub_right,hx,hy,sub_zero,mul_zero]

theorem restore (hq : ∀ S x, 0 < entries q S x) (hk : 1 ≤ k) (hd : 0 < d)
    (hx : Centered X) (hy : Source.Bound q k d D Y) (h : Shifts hh (2*k) d 0 (X-Y)) :
    Source.Bound q k d (D+D) X := by
  obtain ⟨w,hw,rfl⟩ := hy
  obtain ⟨c,hc⟩ := scalar hq hk hd h
  have hz := zeroMean_decays (by omega) hw
  have hv := Centered.layers hq (by omega) hd hz (zeroMean_mean _ _)
  obtain ⟨b,hb⟩ := zeroMean_sum hd hk hw
  refine ⟨zeroMean q w,hz,(unique_center hx hv ⟨c+b,?_⟩).symm⟩
  rw [add_smul,← hc,← hb]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
