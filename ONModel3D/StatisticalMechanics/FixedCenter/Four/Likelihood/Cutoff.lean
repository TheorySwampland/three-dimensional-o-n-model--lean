module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Column
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Splice

/-! A bound on the two real coordinate maxima suffices for the radius
condition. Replacing one column preserves the other coordinate bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

open Mesh

theorem safe_of_maximum (G : Graph N V E) (q : Base N V E) (W : Sample m (Index E))
    (i : Side E) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (hsmall : b*C + 2*R ≤ 1/2)
    (hc : ‖q.2 (i.1,true)‖ ≤ C) (hw : ∀ l, maximum W ((i,true),l) ≤ R) :
    safe (radii (G.path Δ (q,W)) i) := by
  intro j
  have hs := Convert.time_pos hΔ j
  have hb : Polar.time Δ j ≤ b := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hΔ.le) hm
    exact_mod_cast j.isLt
  have h₁ : ‖(Polar.time Δ j : ℂ) * G.drift q (i,true)‖ ≤ b*C := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_mul hb (amp_le G q hc) (norm_nonneg _) (hs.le.trans hb)
  have hx (l : Fin 2) : |X W (j.val+1) ((i,true),l)| ≤ R :=
    (abs_X_le W _ (Nat.succ_le_of_lt j.isLt)).trans (hw l)
  have h₂ : ‖point (X W (j.val+1)) (i,true)‖ ≤ 2*R := by
    rw [two_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hx 0) (hx 1))
  have he : |radii (G.path Δ (q,W)) i j - 1| ≤ b*C + 2*R := by
    rw [radii, ← norm_one (α := ℂ)]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    simp only [Graph.path, Graph.Z, add_assoc, add_sub_cancel_left]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (he.trans hsmall)
  constructor <;> linarith only [h₃, h₄]

variable [DecidableEq E]

theorem splice_agree (W : Sample m (Index E)) (i : Index E) (w w' : Clip.Column m) :
    Agree i (Clip.splice W i w) (Clip.splice W i w') := by
  intro l hl j
  rw [Clip.X_splice, Clip.X_splice, Function.update_of_ne hl, Function.update_of_ne hl]

theorem splice_near (W : Sample m (Index E)) (i : Index E) (w w' : Clip.Column m)
    (hdist : ∀ j : Fin m, |X w (j.val+1) () - X w' (j.val+1) ()| ≤ d) :
    Near d i (Clip.splice W i w) (Clip.splice W i w') := by
  intro j
  rw [Clip.X_splice, Clip.X_splice, Function.update_self, Function.update_self]
  exact hdist j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
