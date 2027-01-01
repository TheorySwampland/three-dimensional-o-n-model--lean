module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Moving
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A slowly increasing spatial radius always lies in the
chosen panel. The same estimates absorb all fixed polynomial prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Asymptotics Finset Meet Meet.Green
open scoped Topology Classical

variable {X : Type*} [NormedAddCommGroup X] {l : Filter ℕ}
    {a : ℕ → ℝ} {S R : ℕ → ℕ} {δ : ℝ}

theorem in_panel (ha : PositiveScale l a)
    (hR : Slow l a (fun s => (R s:ℝ)))
    (hS : ∀ᶠ s in l, 4/(1+(S s:ℝ)) ≤ a s^2) : ∀ᶠ s in l, R s ≤ S s := by
  have he := (rate_power ha 2).mul
    (Taylor.slow_add (Taylor.slow_const ha 1) hR 1 one_pos)
  have ht := he.congr_right (rate_mul a ((2:ℕ):ℝ) (-1))
  have hu := ht.trans_tendsto (rate_small ha (by norm_num))
  filter_upwards [hu.eventually_lt_const (by norm_num : (0:ℝ) < 4),hS] with s h hS
  rw [div_le_iff₀ (by positivity)] at hS
  by_contra! hn
  exact (h.trans_le hS).not_ge (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Nat.cast_le.mpr hn.le)) (sq_nonneg _))

theorem slow_exp {z : ℕ → ℝ} (ha : PositiveScale l a) (hz : Slow l a z) (hδ : 0 < δ) :
    ∀ᶠ s in l, z s ≤ Real.exp (δ*window a s) := by
  have hδ' := half_pos hδ
  obtain ⟨C,_,hc⟩ := (hz _ hδ').exists_pos
  have ht := (rate_small ha hδ').const_mul C
  rw [mul_zero] at ht
  filter_upwards [hc.bound,ht.eventually_le_const one_pos] with s h₀ h₁
  rw [Real.norm_of_nonneg (rate_pos _ _ _).le] at h₀
  refine ((Real.le_norm_self _).trans h₀).trans ?_
  have he : rate a (-(δ/2)) s = rate a (δ/2) s * Real.exp (δ*window a s) := by
    rw [rate,rate,← Real.exp_add]
    congr 1
    ring
  rw [he,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h₁

variable [NormedSpace ℝ X] {q : ℕ → FormalMultilinearSeries ℝ X ℝ}
    {p : ℕ → FormalMultilinearSeries ℝ X X} {k : ℕ}

theorem composition (ha : PositiveScale l a) (hp : Controlled l a p)
    (hq : ∀ j ≤ k, Slow l a (fun s => q s j)) :
    Slow l a (fun s => (q s).comp (p s) k) := by
  intro δ hδ
  refine IsBigO.fun_sum (s := univ)
    (A := fun c s => (q s).compAlongComposition (p s) c) fun c _ => ?_
  have hp' := slow_prod (z := fun i s => ‖p s (c.blocksFun i)‖) (S := univ) ha
    (fun i _ => (hp _).norm)
  exact (IsBigO.of_norm_le fun s => (q s).compAlongComposition_norm (p s) c).trans
    ((hq c.length c.length_le).norm.mul hp' δ hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
