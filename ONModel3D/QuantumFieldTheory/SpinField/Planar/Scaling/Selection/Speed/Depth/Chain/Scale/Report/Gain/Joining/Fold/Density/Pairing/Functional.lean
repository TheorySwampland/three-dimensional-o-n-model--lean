module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the exterior reading to each input on the common terminal ring. The two functionals need not use the same exterior observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Finset PowerSeries WordJet TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I] {Q : Model Ω} {P : Kernel Ω I}
    {k : ℕ} {r δ η F G A B H : ℝ} {f g : I → Direction}

def reading (Q : Model Ω) (O : Ω → Direction) (P : Kernel Ω I) :
    (I → Direction) →ₗ[Direction] Direction :=
  (Relay.pairing Q O).comp
    ({
      toFun := report P
      map_add' := by
        intro f g
        funext x
        simp only [report,Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := by
        intro c f
        funext x
        simp only [report,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm .. } : (I → Direction) →ₗ[Direction] (Ω → Direction))

theorem reading_apply (Q : Model Ω) (O : Ω → Direction) (P : Kernel Ω I)
    (f : I → Direction) : reading Q O P f = Q.law (O * report P f) := rfl

omit [Fintype I] in
theorem determinant (L R : (I → Direction) →ₗ[Direction] Direction) (f g : I → Direction) :
    L f * R g - L g * R f = L (fun i => R (wedge f g i)) := by
  have he : (fun i => R (wedge f g i)) = R g • f - R f • g := by
    funext i
    have hw : wedge f g i = f i • g - g i • f := by
      funext j
      rfl
    rw [hw,map_sub,map_smul,map_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

omit [Fintype I] in
theorem wedge_bound (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ i, testNorm k r (f i) ≤ F) (hg : ∀ i, testNorm k r (g i) ≤ G)
    (i j : I) : testNorm k r (wedge f g i j) ≤ 2*F*G := by
  exact (map_sub_le_add ..).trans ((add_le_add
    ((map_mul_le_mul ..).trans (mul_le_mul (hf i) (hg j) (apply_nonneg ..) hF))
    ((map_mul_le_mul ..).trans (mul_le_mul (hg i) (hf j) (apply_nonneg ..) hG))).trans_eq
      (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
