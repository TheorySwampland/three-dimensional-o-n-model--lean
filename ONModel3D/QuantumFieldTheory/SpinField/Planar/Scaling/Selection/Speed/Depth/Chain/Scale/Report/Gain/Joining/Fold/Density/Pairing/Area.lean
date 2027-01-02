module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Independent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contract the two copies successively. The main term uses the absolute area, while only the additive errors see the pointwise bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Finset PowerSeries WordJet TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I] {Q : Model Ω} {P : Kernel Ω I}
    {k : ℕ} {r δ η F G A B H : ℝ} {f g : I → Direction}

def Controlled (Q : Model Ω) (P : Kernel Ω I) (k : ℕ) (r δ η A : ℝ)
    (L : (I → Direction) →ₗ[Direction] Direction) :=
  ∀ (u : I → Direction) (H : ℝ), 0 ≤ H → (∀ i, testNorm k r (u i) ≤ H) →
    testNorm k r (L u) ≤ A*((1+δ)*Q.fare P k r u + η*H)

variable {L R : (I → Direction) →ₗ[Direction] Direction}

theorem Controlled.integrated (hR : Controlled Q P k r δ η B R)
    (hH : 0 ≤ H) (hw : ∀ i j, testNorm k r (wedge f g i j) ≤ H) :
    Q.fare P k r (fun i => R (wedge f g i)) ≤
      B*((1+δ)*Wedge.area Q P k r f g + η*H) := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (hR (wedge f g i) H hH (hw i)) (Q.charge_nonneg P i)).trans_eq ?_
  have he : (∑ i, Q.charge P i * (B * (η * H))) = B * (η * H) := by
    rw [← sum_mul,Q.charge_total,one_mul]
  simp only [mul_add,sum_add_distrib]
  rw [he]
  refine congrArg (· + _) ?_
  rw [Wedge.area,Wedge.both,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Model.fare]
  ring

theorem Controlled.area (hL : Controlled Q P k r δ η A L)
    (hR : Controlled Q P k r δ η B R)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ i, testNorm k r (f i) ≤ F) (hg : ∀ i, testNorm k r (g i) ≤ G) :
    testNorm k r (L f * R g - L g * R f) ≤
      A*B*((1+δ)^2*Wedge.area Q P k r f g + (2*(1+δ)+η)*η*(2*F*G)) := by
  have hw := wedge_bound hF hG hf hg
  have hH : 0 ≤ 2*F*G := by positivity
  have hu (i : I) : testNorm k r (R (wedge f g i)) ≤ B*((1+δ)*(2*F*G)+η*(2*F*G)) :=
    (hR _ _ hH (hw i)).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (Wedge.fare_le Q P (hw i)) (by positivity)) le_rfl) hb)
  rw [determinant L R]
  exact (hL _ _ (by positivity) hu).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hR.integrated hH hw)
      (by positivity)) le_rfl) ha).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
