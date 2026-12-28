module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Refinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From a common finite experiment at each adjacent pair of depths to
an estimate over the full interval of depths. The common experiment may
change at each step. Only the actual directional coefficient must agree
at the shared depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

open Filter Finset Real
open scoped Classical

/-- The parent, the parent after changing the initial layer, the two
forecasts on a common ring and the child on its own ring. -/
structure Step where
  Ω : Type
  I : Type
  atoms : Finset Ω
  legs : Finset I
  q : Ω → ℝ
  before : Ω → Direction
  after : Ω → Direction
  parent : Ω → I → Direction
  changed : Ω → I → Direction
  outer : Ω → I → Direction
  inner : Ω → I → Direction
  child : Ω → I → Direction

namespace Step

variable {u : Step} {k j : ℕ} {B c : ℝ}

def left (u : Step) (k : ℕ) : ℝ := value u.atoms u.q k u.before u.legs u.parent

def right (u : Step) (k : ℕ) : ℝ := value u.atoms u.q k u.after u.legs u.child

/-- Individual fourth moments are required only for the changed leg
projected to the exterior. The subword and positive-degree tests are
those of the remaining forecasts. -/
def Valid (u : Step) (k j : ℕ) (B c : ℝ) : Prop :=
  ∃ (A : u.Ω → ℝ) (W δ : ℝ), δ ≤ exp (-4*c*j) ∧ W ≤ exp (2*c*j) ∧
    Adjacent u.atoms u.q k u.legs u.before u.after u.parent u.changed A B W δ ∧
    Adjacent u.atoms u.q k u.legs u.after u.after u.changed u.outer A B W δ ∧
    Adjacent u.atoms u.q k u.legs u.after u.after u.outer u.inner A B W δ ∧
    Adjacent u.atoms u.q k u.legs u.after u.after u.inner u.child A B W δ

theorem Valid.bound (h : u.Valid k j B c) :
    |u.left k - u.right k| ≤ 4 * (4*B)^u.legs.card * exp (-(2*c)*j) := by
  obtain ⟨A, W, δ, hd, hw, h₁, h₂, h₃, h₄⟩ := h
  exact compare_depths h₁ h₂ h₃ h₄ (hd.trans_eq (by congr 1; ring)) hw

theorem Valid.short (h : u.Valid k j B c) (hb : 1 ≤ B)
    (hl : u.legs.card * log (4*B) ≤ c * j) :
    ‖u.left k - u.right k‖ ≤ 4 * exp (-c*j) := by
  rw [Real.norm_eq_abs]
  have he := exp_le_exp.mpr hl
  rw [exp_natCast_mul, exp_log (by linarith only [hb] : 0 < 4*B)] at he
  refine h.bound.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 4)) (exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

end Step

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {k : ℕ} {B L c : ℝ}
    {v : ℕ → ι → ℝ} {t : ι → ℝ}

/-- A variable terminal depth is allowed. In particular the terminal
error may vanish for a positive degree, while the true magnetic moment
at degree zero is recovered separately. -/
theorem adjacent (ha : Meet.PositiveScale l a) (hb : 1 ≤ B) (hc : 0 < c)
    (h : ∀ᶠ D : ℕ in atTop, ∃ K ≥ (0:ℝ), ∀ᶠ s in l,
      ∃ n ≥ Meet.depth a D s, ∃ p : ℕ → ℝ,
        p (Meet.depth a D s) = v D s ∧ ‖p n - t s‖ ≤ K * exp (-c*n) ∧
        ∀ j ∈ Ico (Meet.depth a D s) n, ∃ u : Step,
          u.Valid k j B c ∧ (u.legs.card : ℝ) ≤ L * Meet.window a s ∧
          p j = u.left k ∧ p (j+1) = u.right k) :
    Meet.Adjacent l a v t := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, ht.eventually_ge_atTop (L * log (4*B))] with D hD hcost
  obtain ⟨K, hK, hs⟩ := hD
  refine ⟨K + 4, by positivity, ?_⟩
  filter_upwards [hs, ha.large] with s h₀ hw
  obtain ⟨n, hn, p, hp, he, hu⟩ := h₀
  refine ⟨n, hn, p, hp, he.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num)) (exp_pos _).le), ?_⟩
  intro j hj
  obtain ⟨u, hv, hlen, h₁, h₂⟩ := hu j hj
  rw [h₁, h₂]
  refine le_trans (hv.short hb ?_) (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hK) (exp_pos _).le)
  have h₃ := mul_le_mul_of_nonneg_right hcost (zero_le_one.trans hw)
  have h₄ := (Meet.lower_depth a D s).trans (Nat.cast_le.mpr (mem_Ico.mp hj).1)
  refine (mul_le_mul_of_nonneg_right hlen (log_nonneg (by linarith only [hb]))).trans ?_
  rw [mul_right_comm L]
  exact h₃.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₄ hc.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
