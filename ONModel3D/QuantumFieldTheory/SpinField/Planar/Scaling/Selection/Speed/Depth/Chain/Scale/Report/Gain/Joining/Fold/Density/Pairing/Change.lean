module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Sweep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare four scalar readings after both exterior tests have been transported to one ring. A pointwise cap is needed only in the two approximation errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Finset PowerSeries WordJet TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I] {Q : Model Ω} {P : Kernel Ω I}
    {k : ℕ} {r δ η F G A B H : ℝ} {f g : I → Direction}

variable {L R : (I → Direction) →ₗ[Direction] Direction} {e : ℝ}

theorem Controlled.bound (hL : Controlled Q P k r δ η A L)
    (ha : 0 ≤ A) (hd : 0 ≤ δ) (hF : 0 ≤ F)
    (hf : ∀ i, testNorm k r (f i) ≤ F) :
    testNorm k r (L f) ≤ A*((1+δ+η)*F) :=
  (hL f F hF hf).trans (mul_le_mul_of_nonneg_left
    ((add_le_add (mul_le_mul_of_nonneg_left (Wedge.fare_le Q P hf)
      (by positivity : 0 ≤ 1+δ)) le_rfl).trans_eq (by ring)) ha)

theorem Controlled.product (hL : Controlled Q P k r δ η A L)
    (hR : Controlled Q P k r δ η B R)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ δ)
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ i, testNorm k r (f i) ≤ F) (hg : ∀ i, testNorm k r (g i) ≤ G)
    {u v : Direction} (hu : testNorm k r (u - L f) ≤ A*e)
    (hv : testNorm k r (v - R g) ≤ B*e) :
    testNorm k r (u*v - L f * R g) ≤ A*B*e*((1+δ+η)*(F+G)+e) := by
  have hx := map_add_le_add (testNorm k r) (u - L f) (L f)
  rw [sub_add_cancel] at hx
  exact (Scalar.product_error (hx.trans (add_le_add hu (hL.bound ha hd hF hf)))
    (hR.bound hb hd hG hg) hv hu).trans_eq (by ring)

theorem Controlled.change (hL : Controlled Q P k r δ η A L)
    (hR : Controlled Q P k r δ η B R)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ i, testNorm k r (f i) ≤ F) (hg : ∀ i, testNorm k r (g i) ≤ G)
    {u v u' v' : Direction}
    (hu : testNorm k r (u - L f) ≤ A*e) (hv : testNorm k r (v - L g) ≤ A*e)
    (hu' : testNorm k r (u' - R f) ≤ B*e) (hv' : testNorm k r (v' - R g) ≤ B*e) :
    testNorm k r (u*v' - v*u') ≤
      A*B*((1+δ)^2*Wedge.area Q P k r f g + (2*(1+δ)+η)*η*(2*F*G) +
        2*e*((1+δ+η)*(F+G)+e)) := by
  have hx := hL.product hR ha hb hd hF hG hf hg hu hv'
  have hy := hL.product hR ha hb hd hG hF hg hf hv hu'
  rw [show u*v' - v*u' = (L f*R g - L g*R f) +
    ((u*v' - L f*R g) - (v*u' - L g*R f)) by ring]
  refine (map_add_le_add ..).trans ((add_le_add
    (hL.area hR ha hb hd he hF hG hf hg) ((map_sub_le_add ..).trans
      (add_le_add hx hy))).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
