module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Sweep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge the deviation of the annular sweep at the local mass plus a fixed multiple of the absolute comparison error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J κ : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype κ]
    {k n : ℕ} {r q δ ε η M K : ℝ}
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {D : Scalar.Charge I} {E : Scalar.Charge J}
    {f : I → Direction}

namespace Scalar

variable {gate : κ → κ → ℝ} {inside : κ → J → ℝ}
    {H : κ → κ → Direction} {F : κ → J → Direction}
    {a b : κ → Direction} {v : ℝ}

def price (κ : Type) [Fintype κ] (M : ℝ) :=
  4+4*M+3*(Fintype.card κ:ℝ)^2*M^2

theorem price_pos (κ : Type) [Fintype κ] (hM : 0 ≤ M) : 0 < price κ M := by
  unfold price
  positivity

theorem budget (κ : Type) [Fintype κ] (hM : 0 ≤ M) (hv : 0 ≤ v) (he : 0 ≤ η)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    4*δ*(M*v+η) + discrepancy κ M δ (M*v) (δ*v+η) ≤
      price κ M * δ * v + price κ M * η := by
  unfold price discrepancy
  linarith only [mul_le_of_le_one_left he hu,mul_nonneg hd hv,mul_nonneg hM he,
    mul_nonneg (sq_nonneg (Fintype.card κ:ℝ)) (mul_nonneg (sq_nonneg M) he)]

def predicted (Q : Model Ω) (T : Kernel Ω J) (P : Kernel Ω I) (k : ℕ) (r δ : ℝ)
    (H : κ → κ → Direction) (F : κ → J → Direction) (a : κ → Direction)
    (f : I → Direction) (y : J) :=
  Q.predict T P k r δ f y - part H F a y

theorem estimate (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ η) (hm : 1 ≤ M)
    (h : Perturbation k r M δ gate inside H F)
    (hb : ∀ i, testNorm k r (b i) ≤ M * D.mass k r f)
    (ha : ∀ i, testNorm k r (a i-b i) ≤ δ * D.mass k r f + η)
    (hc : E.mean (Q.average T P (fun i => testNorm k r (f i))) ≤ M * D.mass k r f + η) :
    E.mass k r (predicted Q T P k r δ H F a f-original Q T P gate inside b f) ≤
      price κ M * δ * D.mass k r f + price κ M * η := by
  refine le_trans ?_ (budget κ (zero_le_one.trans hm) (D.mass_pos ..) he hd (by linarith only [hu]))
  let u := discrepancy κ M δ (M*D.mass k r f) (δ*D.mass k r f + η)
  refine le_trans (b := E.mean (fun y =>
    4*δ*Q.average T P (fun i => testNorm k r (f i)) y + u)) (E.mean_mono fun y => ?_) ?_
  · rw [Pi.sub_apply,predicted,original,sub_sub_sub_comm]
    exact (map_sub_le_add _ _ _).trans (add_le_add (Q.predict_change T P hd hu k r f y)
      (h.adjust hb ha y))
  rw [Charge.mean]
  simp only [mul_add,sum_add_distrib,← sum_mul,E.total,one_mul]
  refine add_le_add ?_ le_rfl
  rw [← mul_add (4*δ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4*δ))
  rw [Charge.mean,mul_sum]
  exact (sum_congr rfl fun _ _ => mul_left_comm ..).le

end Scalar

namespace Scalar

variable {gate : κ → κ → ℝ} {inside : κ → J → ℝ}
    {H : κ → κ → Direction} {F : κ → J → Direction}
    {a b : κ → Direction} {ρ : ℝ}

theorem travel (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ η) (hm : 1 ≤ M)
    (h : Perturbation k r M δ gate inside H F)
    (hb : ∀ i, testNorm k r (b i) ≤ M * D.mass k r f)
    (ha : ∀ i, testNorm k r (a i-b i) ≤ δ * D.mass k r f + η)
    (hc : E.mean (Q.average T P (fun i => testNorm k r (f i))) ≤ M * D.mass k r f + η)
    (hK : 0 ≤ K) (hf : ∀ i, testNorm k r (f i) ≤ K) (hE : E.Domination M)
    (row : κ → (I → ℝ) → ℝ) (hr : ∀ i n, observe n r (b i) = row i (slice r f n))
    (hs : Step D E q M ρ (sweep Q T P gate inside row)) :
    Travel D E q M (M*(price κ M*δ)) (((k:ℝ)+1)*(ρ*K)+M*(price κ M * η))
      k r f (predicted Q T P k r δ H F a f) :=
  hs.travel hK hf (slice_original gate inside row b hr) hE hm
    (mul_nonneg (price_pos _ (zero_le_one.trans hm)).le hd)
    (mul_nonneg (price_pos _ (zero_le_one.trans hm)).le he)
    (estimate hd hu he hm h hb ha hc)

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
