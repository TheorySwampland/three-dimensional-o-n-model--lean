module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Arm
import Mathlib.Tactic.Linarith

/-! Joining a measured arm to any previous diagram consumes one
bounded increase in the logarithmic window. A surviving original
item determines the clock, including after earlier cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network Network.Flow Real
open Network.Flow.Room (armCost capSize inner_size fits_inner)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {B W : ℝ} {x : Point 2} {a : ℤ} {n : ℕ}
    {v : Flow.Family} {t t₀ t' : F.Tone} {q : Sphere}

def joinRate (F : Frame κ) (B : ℝ) := max (retained F B)
  (3*B + overhead F (retained F B) + |armCost F (capSize F)|)

theorem joined (hf : Fit F) (b : Fin F.ends.count) (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hs : Measure.Scope t₀ t x a v (B*W))
    (ht : t'.val.val = Flow.shrink F.ratio.val F.period F.period_pos
      (join v (Flow.arm F.ratio F.ends.unit (F.ends.inner b) q n)))
    (hn : (n:ℝ) ≤ B*W) (hl : exp (-(B*W)) ≤ F.period^a * q.2.val)
    (hu : F.period^a * q.2.val ≤ exp (B*W))
    (hx : radius (x + F.period^a • q.1 - Limb.origin t₀) ≤ exp (B*W)) :
    Measure.Scope t₀ t' x a (join v (Flow.arm F.ratio F.ends.unit (F.ends.inner b) q n))
      (bound F (joinRate F B) * W) := by
  have hv : v.1 ≠ 0 := by
    have h := label_nonempty t.val
    rw [hs.label] at h
    exact h
  let i : Fin v.1 := ⟨0,Nat.pos_of_ne_zero hv⟩
  obtain ⟨h₀,h₁,h₂⟩ := anchor hB hW hs i
  have hw := zero_le_one.trans hW
  have hb := retained_le F B
  have hh := mul_le_mul_of_nonneg_right hb hw
  have he := pad F (hB.trans hb) hW (zpow_pos F.period_pos a) i h₀ h₁ h₂
    ((exp_le_exp.mpr (neg_le_neg hh)).trans hl)
    (hu.trans (exp_le_exp.mpr hh)) (hx.trans (exp_le_exp.mpr hh))
  have hj : retained F B ≤ joinRate F B := le_max_left _ _
  have hk := mul_le_mul_of_nonneg_right hj hw
  let u := Flow.arm F.ratio F.ends.unit (F.ends.inner b) q n
  let k : Fin (join v u).1 := Fin.castAdd u.1 i
  have hitem : (join v u).2 k = v.2 i := by simp only [join,k,Fin.append_left]
  refine witness ((hB.trans hb).trans hj) hW ht ?_ k ?_ ?_ ?_
  · have hc : expense F.ratio.val v.2 ≤ B*W := by
      have h := hs.size
      rw [Frame.size,hs.label] at h
      exact (expense_scale _ _).symm.trans_le h
    refine ((fits_inner hf b).arm hf (inner_size F b) v q n).size.trans ?_
    have hz : 3*B + overhead F (retained F B) + |armCost F (capSize F)| ≤ joinRate F B :=
      le_max_right _ _
    change expense F.ratio.val (Flow.pad v q).2 + (armCost F (capSize F) + n*2) ≤ _
    linarith only [he,hc,hn,mul_le_mul_of_nonneg_right hz hw,le_abs_self (armCost F (capSize F)),
      le_mul_of_one_le_right (abs_nonneg (armCost F (capSize F))) hW]
  · rw [hitem]
    exact (exp_le_exp.mpr (neg_le_neg hk)).trans h₀
  · rw [hitem]
    exact h₁.trans (exp_le_exp.mpr hk)
  rw [hitem]
  exact h₂.trans (exp_le_exp.mpr hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end
