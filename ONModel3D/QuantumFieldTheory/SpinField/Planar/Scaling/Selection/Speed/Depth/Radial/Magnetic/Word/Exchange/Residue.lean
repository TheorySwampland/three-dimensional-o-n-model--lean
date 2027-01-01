module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two independently transported scalar readings determine their product by a same-distance reference pair. The estimate works for any two rounding offsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real TreeJet WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J O : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype O]
    {Q : Model Ω} {P : Kernel Ω I} {Y : Kernel Ω J} {T : Kernel Ω O}
    {k : ℕ} {r δ η M E B c : ℝ} {f : I → Direction} {u v : J → Direction}

variable {x y z : Direction} {b b' : O → Direction}

theorem Level.anchor (h : Level Q Y k r B E u v x)
    (hs : Q.Faithful (Y.join T) k r δ η)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hη : η ≤ E) (he : 0 ≤ E) (hB : 1 ≤ B)
    (hb : ∀ o, testNorm k r (b o) ≤ B) :
    testNorm k r (paired Q Y T u b - x*paired Q Y T v b) ≤ 15*B^4*E := by
  have hp := zero_le_one.trans hB
  have hv := right hs hd hp (by positivity) h.residual hb
  have hh : paired Q Y T (u-along v x) b = paired Q Y T u b - x*paired Q Y T v b := by
    have hx := scalar Q Y T u v b 1 x
    simp only [one_mul] at hx
    exact hx
  rw [hh] at hv
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.price hp)
    (add_nonneg zero_le_one hd)
  have h₂ := mul_le_mul_of_nonneg_right hd' (show 0 ≤ 6*B^3*E*B by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hη (show 0 ≤ 3*B*B by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (show 2 ≤ 4 by decide)) he
  linarith only [hv,h₁,h₂,h₃,h₄]

theorem residues (h₀ : Level Q Y k r B E u v x) (h₁ : Level Q T k r B E b b' y)
    (hs : Q.Faithful (Y.join T) k r δ η) (ht : Q.Faithful (T.join Y) k r δ η)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hη : η ≤ E) (he : 0 ≤ E) (hB : 1 ≤ B)
    (hz : testNorm k r (paired Q Y T u b - z) ≤ E)
    (hu : testNorm k r (1-paired Q Y T v b') ≤ E) :
    testNorm k r (x*y-z) ≤ 50*B^4*E := by
  have ha := h₀.anchor hs hd hd' hη he hB h₁.first
  have hb := h₁.anchor ht hd hd' hη he hB h₀.second
  rw [paired_symm Q T Y b v,paired_symm Q T Y b' v] at hb
  let F := paired Q Y T u b
  let G := paired Q Y T v b
  let H := paired Q Y T v b'
  have hx : testNorm k r (x*y) ≤ 4 :=
    (map_mul_le_mul ..).trans ((mul_le_mul h₀.norm h₁.norm (apply_nonneg ..)
      (by norm_num)).trans (by norm_num))
  have h : x*y-z = (x*y*(1-H) - x*(G-y*H)) - (F-x*G) + (F-z) := by ring
  rw [h]
  refine (map_add_le_add ..).trans ((add_le_add
    ((map_sub_le_add ..).trans (add_le_add
      ((map_sub_le_add ..).trans (add_le_add
        ((map_mul_le_mul ..).trans (mul_le_mul hx hu (apply_nonneg ..) (by norm_num)))
        ((map_mul_le_mul ..).trans (mul_le_mul h₀.norm hb (apply_nonneg ..) (by norm_num)))))
      ha)) hz).trans ?_)
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 4) hB) he
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
