module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Rate
import Mathlib.Tactic.Linarith

/-! Finite-degree actual expansions in the logarithmic window.
Their coefficients can have subexponential growth on that window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

open FormalMultilinearSeries

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {a : ι → ℝ} {y : ι → E} {p : ι → FormalMultilinearSeries ℝ E F}
    {q : ι → FormalMultilinearSeries ℝ F G}

/-- In each prescribed degree the loss can be fixed arbitrarily
small, after the degree and the window multiplier have been fixed. -/
def Controlled (l : Filter ι) (a : ι → ℝ) (p : ι → FormalMultilinearSeries ℝ E F) : Prop :=
  ∀ i, Slow l a (fun s => p s i)

theorem Controlled.along (hp : Controlled l a p) (hq : Controlled l a q)
    (ha : PositiveScale l a) {n : ℕ} (c : Composition n) :
    Slow l a (fun s => (q s).compAlongComposition (p s) c) := by
  have hprod := slow_prod (z := fun i s => ‖p s (c.blocksFun i)‖) (S := univ)
    ha (fun i _ => (hp _).norm)
  intro δ hd
  exact (IsBigO.of_norm_le fun s => (q s).compAlongComposition_norm (p s) c).trans
    ((hq _).norm.mul hprod δ hd)

theorem Controlled.comp (hp : Controlled l a p) (hq : Controlled l a q)
    (ha : PositiveScale l a) :
    Controlled l a (fun s => (q s).comp (p s)) := by
  intro n δ hd
  exact IsBigO.fun_sum (s := univ) (A := fun c s => (q s).compAlongComposition (p s) c)
    (fun c _ => hp.along hq ha c δ hd)

theorem diagonal {i : ℕ} {f : ι → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F}
    (hf : Slow l a f) (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    {δ : ℝ} (hd : 0 < δ) :
    (fun s => f s (fun _ => y s)) =O[l] rate a (i-δ) := by
  have h₁ : (fun s => ‖y s‖) =O[l] rate a 1 :=
    (IsBigO.of_norm_eventuallyLE (hy.mono fun _ h => (norm_norm _).le.trans h)).trans
      (scale_rate ha)
  have h₂ (s : ι) : ‖f s (fun _ => y s)‖ ≤ ‖f s‖ * ‖y s‖^i := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (f s).le_opNorm (fun _ => y s)
  refine (IsBigO.of_norm_le h₂).trans (((hf δ hd).norm_left.mul (h₁.pow i)).congr_right ?_)
  intro s
  rw [rate_pow, rate_mul, one_mul, sub_eq_add_neg, add_comm]

theorem Controlled.small (hp : Controlled l a p) (ha : PositiveScale l a)
    (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s) (h₀ : ∀ s, p s 0 = 0) (m : ℕ) :
    jet p m y =O[l] rate a (9/10) := by
  apply IsBigO.fun_sum (s := range (m+1)) (A := fun i => term p i y)
  intro i _
  by_cases hi : i = 0
  · subst i
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards with s
    rw [term, h₀, _root_.zero_apply, norm_zero]
    exact (rate_pos _ _ _).le
  have hm : (1:ℝ) ≤ i := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi)
  exact (diagonal (hp i) ha hy (by norm_num : (0:ℝ) < 1/10)).trans
    (rate_mono ha (by linarith only [hm]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
