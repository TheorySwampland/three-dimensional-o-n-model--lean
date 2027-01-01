module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Estimate the product of two formal readings and the product of
their actual scalar replacements. An entire joint observation is
charged just once against the common law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Menu

open Finset PowerSeries WordJet
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {P : Kernel Ω I} {T : Kernel Ω J} {k : ℕ} {r δ η K ε : ℝ}

private theorem sum_fare (Q : Model Ω) (P : Kernel Ω I)
    (f : I → Direction) (h : ∀ i, testNorm k r (f i) ≤ K) :
    Q.fare P k r f ≤ K := by
  calc
    _ ≤ ∑ i, Q.charge P i * K := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (Q.charge_nonneg P i)
    _ = K := by rw [← sum_mul,Q.charge_total,one_mul]

theorem comparison (h : Q.Faithful P k r δ η) (hd : 0 ≤ δ) (hK : 0 ≤ K)
    (f g : I → Direction) (hf : ∀ i, testNorm k r (f i) ≤ K)
    (he : ∀ i, testNorm k r (f i-g i) ≤ ε) :
    testNorm k r (Q.law (report P f) - Q.mean P g) ≤ δ*K + η*K + ε := by
  have hh := (h f K hK hf).trans (add_le_add
    (mul_le_mul_of_nonneg_left (sum_fare Q P f hf) hd) le_rfl)
  have hc : Q.mean P f - Q.mean P g = Q.mean P (f-g) := by
    simp only [Model.mean,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [← sub_add_sub_cancel _ (Q.mean P f)]
  exact (map_add_le_add _ _ _).trans (add_le_add hh
    (by rw [hc]; exact (Q.fare_mean ..).trans (sum_fare Q P _ he)))

theorem pair_cost (u v : Direction) (x y : ℝ)
    (hu : testNorm k r u ≤ K) (hv : testNorm k r v ≤ K)
    (hx : |x| ≤ K) (ha : testNorm k r (u-C x) ≤ ε) (hb : testNorm k r (v-C y) ≤ ε) :
    testNorm k r (u*v-C (x*y)) ≤ ε*K+K*ε := by
  have hK := (apply_nonneg ..).trans hu
  have he := (apply_nonneg ..).trans ha
  have hc : testNorm k r (C x) ≤ K := by simpa only [testNorm,radius_C,realNorm_eq] using hx
  rw [map_mul,← sub_add_sub_cancel _ (C x*v),← sub_mul,← mul_sub]
  exact (map_add_le_add _ _ _).trans (add_le_add
    ((map_mul_le_mul _ _ _).trans (mul_le_mul ha hv (apply_nonneg ..) he))
    ((map_mul_le_mul _ _ _).trans (mul_le_mul hc hb (apply_nonneg ..) hK)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Menu
