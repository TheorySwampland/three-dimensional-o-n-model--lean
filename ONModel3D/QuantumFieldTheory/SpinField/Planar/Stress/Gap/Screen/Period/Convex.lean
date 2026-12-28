module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Convex.Feature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Convex.Decay
import Mathlib.Tactic.Abel

/-! # Log convexity and uniform smallness of separated angular currents -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge

variable {B H : Type} {L : ℕ} [NeZero L]

namespace Convex

omit [NeZero L] in
theorem current_flip (β : ℝ) (s : ℕ) (t : Time L) (z : B) (σ : SpinTable L B) :
    current β t z (σ ∘ flip L s B) = -current β (rev s t - 1) z σ := by
  simp only [current, Function.comp_apply, flip_apply, rev_step,sub_add_cancel]
  rw [im_reverse]
  ring

omit [NeZero L] in
theorem D_flip (β : ℝ) (s : ℕ) (t : Time L) (z : B) (σ : SpinTable L B) :
    D β t z (σ ∘ flip L s B) = -D β (rev s t) z σ := by
  rw [D, D, current_flip, current_flip, show rev s (t-1) - 1 = rev s t by unfold rev; abel]
  ring

variable [Fintype B]

omit [NeZero L] in
theorem V_flip (β : ℝ) (s : ℕ) (t : Time L) (a : B → ℝ) (σ : SpinTable L B) :
    V β t a (σ ∘ flip L s B) = -V β (rev s t) a σ := by
  simp only [V, D_flip, mul_neg, Finset.sum_neg_distrib]

omit [NeZero L] in
theorem continuous_V (β : ℝ) (t : Time L) (a : B → ℝ) : Continuous (V β t a) := by
  have hc (r : Time L) (z : B) : Continuous (current β r z) :=
    continuous_const.mul (XY.continuous_im.comp
      ((continuous_apply (r,z)).div' (continuous_apply (r+1,z))))
  exact continuous_finsetSum _ fun z _ => continuous_const.mul ((hc _ z).add (hc _ z))

theorem V_test {s i : ℕ} (hi : 1 ≤ i) (hl : i+s < L) (β : ℝ) (a : B → ℝ) :
    Test (half L s B) (V β (i : Time L) a) := by
  have h₀ (z : B) : ((i:Time L),z) ∈ half L s B := by
    rw [mem_half]
    change (i:Time L).val + s ≤ L
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  have h₁ (z : B) : ((i:Time L)-1,z) ∈ half L s B := by
    rw [mem_half]
    change ((i:Time L)-1).val + s ≤ L
    rw [show (i:Time L)-1 = ((i-1:ℕ):Time L) by
      rw [Nat.cast_sub hi,Nat.cast_one],ZMod.val_natCast_of_lt (by omega)]
    omega
  have h₂ (z : B) : ((i:Time L)+1,z) ∈ half L s B := by
    rw [mem_half]
    change ((i:Time L)+1).val + s ≤ L
    rw [← Nat.cast_add_one,ZMod.val_natCast_of_lt (by omega)]
    omega
  refine ⟨continuous_V _ _ _, ?_⟩
  intro σ τ he
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [D,current,sub_add_cancel,he _ (h₀ z),he _ (h₁ z),he _ (h₂ z)]

variable [Fintype H]

theorem form_eq (u v : H → B) (β : ℝ) (s m n : ℕ) (a b : B → ℝ) :
    form (weight L u v β) (flip L s B) (V β (n:Time L) b) (V β (m:Time L) a) =
      K u v β ((m+n+s:ℕ):Time L) a b := by
  have he (σ : SpinTable L B) :
      V β (n:Time L) b σ * V β (m:Time L) a (σ ∘ flip L s B) =
      -(V β (rev s (m:Time L)) a σ * V β (n:Time L) b σ) := by
    rw [V_flip]
    ring
  have ht : ((m+n+s:ℕ):Time L) = n - rev s (m:Time L) := by
    unfold rev
    push_cast
    abel
  rw [ht, ← K_translate]
  simp only [form,Twist.average,he,neg_mul,integral_neg,neg_div]

end Convex

variable [Fintype B] [Fintype H]

theorem K_nonneg (u v : H → B) {β : ℝ} (hb : 0 ≤ β)
    {d : ℕ} (hd : 2 ≤ d) (hl : d ≤ L) (a : B → ℝ) :
    0 ≤ K u v β (d:Time L) a a := by
  let m := d / 2
  let s := d % 2
  have hs : s ≤ 1 := by unfold s; omega
  have hm : 1 ≤ m := by unfold m; omega
  have hml : m+s < L := by unfold m s; omega
  have h := Convex.diagonal_positive s u v hs hb (Convex.V_test hm hml β a)
  rw [Convex.form_eq, show m+m+s = d by unfold m s; omega] at h
  exact h

/-- Simultaneous midpoint and mixed-coefficient inequality. -/
theorem K_chord (u v : H → B) {β : ℝ} (hb : 0 ≤ β)
    {p d q : ℕ} (hp : 2 ≤ p) (hpd : p ≤ d) (_hdq : d ≤ q) (hq : q ≤ L)
    (hm : 2*d = p+q) (a b : B → ℝ) :
    K u v β (d:Time L) a b ^ 2 ≤ K u v β (p:Time L) a a * K u v β (q:Time L) b b := by
  let m := p / 2
  let n := q / 2
  let s := p % 2
  have hs : s ≤ 1 := by unfold s; omega
  have h₁ : 1 ≤ m := by unfold m; omega
  have h₂ : 1 ≤ n := by unfold n; omega
  have h₃ : m+s < L := by unfold m s; omega
  have h₄ : n+s < L := by unfold n s; omega
  have h := Convex.mirror_square s u v hs hb (Convex.V_test h₂ h₄ β b)
    (Convex.V_test h₁ h₃ β a)
  rw [Convex.form_eq, Convex.form_eq, Convex.form_eq,
    show m+m+s = p by unfold m s; omega,
    show n+n+s = q by unfold n s; omega,
    show m+n+s = d by unfold m n s; omega] at h
  exact h.trans_eq (mul_comm _ _)

theorem K_mixed (u v : H → B) {β : ℝ} (hb : 0 ≤ β)
    {d : ℕ} (hd : 2 ≤ d) (hl : d ≤ L) (a b : B → ℝ) :
    K u v β (d:Time L) a b ^ 2 ≤ K u v β (d:Time L) a a * K u v β (d:Time L) b b :=
  K_chord u v hb hd le_rfl le_rfl hl (by omega) a b

theorem K_logConvex (u v : H → B) {β : ℝ} (hb : 0 ≤ β)
    {d : ℕ} (hd : 3 ≤ d) (hl : d < L) (a : B → ℝ) :
    K u v β (d:Time L) a a ^ 2 ≤
      K u v β ((d-1:ℕ):Time L) a a * K u v β ((d+1:ℕ):Time L) a a :=
  K_chord u v hb (by omega) (by omega) (by omega) hl (by omega) a a

/-- A single threshold works for all finite cross sections and all
nonnegative inverse temperatures. Only the two diagonal estimates at
the near separation and the antipode enter the bound. -/
theorem K_small {δ C ε : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧
      ∀ (B H : Type) [Fintype B] [Fintype H] (L : ℕ) [NeZero L] (u v : H → B)
        (β : ℝ), 0 ≤ β → ∀ d₀ d : ℕ, 3 ≤ d₀ → δ*L ≤ d₀ → 2*d₀ ≤ d → d ≤ L →
      ∀ A : ℝ, A₀ ≤ A → ∀ a b : B → ℝ,
        K u v β (d₀:Time L) a a ≤ C*A^2 → K u v β (d₀:Time L) b b ≤ C*A^2 →
        K u v β (L:Time L) a a ≤ C → K u v β (L:Time L) b b ≤ C →
        |K u v β (d:Time L) a b| ≤ ε*A^2 := by
  obtain ⟨A₀,h₀,h⟩ := Convex.threshold hδ hC hε
  refine ⟨A₀,h₀,?_⟩
  intro B H _ _ L _ u v β hb d₀ d hd₀ hδL hd hdL A hA a b ha₁ hb₁ ha₂ hb₂
  have hg (c : B → ℝ) :
      Convex.Diagonal L (fun i => K u v β (i:Time L) c c) :=
    ⟨fun _ hi hi' => K_nonneg u v hb hi hi' c,
      fun _ _ _ hp hpd hdq hq hm => K_chord u v hb hp hpd hdq hq hm c c⟩
  have h₁ := h L d₀ d A hA (by omega) hδL hd hdL
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (K_mixed u v hb (by omega) hdL a b).trans ?_
  rw [sq (ε*A^2)]
  exact mul_le_mul (h₁ _ (hg a) ha₁ ha₂) (h₁ _ (hg b) hb₁ hb₂)
    (K_nonneg u v hb (by omega) hdL b) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
