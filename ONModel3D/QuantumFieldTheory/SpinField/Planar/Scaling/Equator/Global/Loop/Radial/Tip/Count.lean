module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Tip.Record
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A logarithmic budget for two tips. The second region may vary
with the finite volume, including the entire exterior of a window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Tip

open Filter MeasureTheory Real Finset
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.Half
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M C d K L : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {F T : Finset ℂ}

def price (F : Finset ℂ) (M C K d : ℝ) :=
  2 * (2 * (Sweep.box (512*(K*max 1 (4*d)))).card * M + 1) +
    2 * levelCost * F.card * (3 * (C*9))

theorem price_nonneg (F : Finset ℂ) (hm : 0 ≤ M) (hc : 0 ≤ C) (K d : ℝ) :
    0 ≤ price F M C K d := by
  have := levelCost_pos
  unfold price
  positivity

theorem tips (h : Tube.Box S U R) (hs : SiteBound S M) (hw : Tube.Box.Bound U R ω C d)
    (hc : 0 ≤ C) (hk : 1 ≤ K) (hl : 0 < L) (hf : Panel.MeshAt K F) (ht : T.card ≤ 2)
    (A : Finset Sweep.Site) :
    ∀ᶠ n in atTop, ∀ B ⊆ U n, Disjoint A B →
      Panel.TippedAt K L (position ω) A B T →
        info (R n) ∅ A B ≤ price F M C K d * (1 + log (2 + L)) := by
  let r := max 1 (4*d)
  have hr : 1 ≤ r := le_max_left _ _
  have hm := (abs_nonneg _).trans (hs 0 ∅)
  filter_upwards [prepared hw (disks T F r L),fixed h hs A,h.finite,
    h.grow.eventually_ge_atTop A] with n hn hfix hv ha B hb hd hp
  let J := usable (position ω) B T F r L
  let Z := records (position ω) (U n) A J
  have hh : info (R n) ∅ A B ≤ remaining (R n) A B Z + J.card * (3*(C*9)) :=
    record hv ha hb hd (fun z hz => hn z (mem_filter.mp hz).1 (usable_large hr z hz)) usable_far
  have h₁ : ((A \ Z).card : ℝ) ≤ 2 * (Sweep.box (512*(K*r))).card := by
    exact_mod_cast (hp.small hf hk hr hl (U n)).trans (Nat.mul_le_mul_right _ ht)
  have h₂ : (J.card : ℝ) ≤ 2 * ((levels L : ℝ) * F.card) := by
    exact_mod_cast usable_size.trans (Nat.mul_le_mul_right _ ht)
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (levels_le hl) (Nat.cast_nonneg F.card)) zero_le_two
  have h₄ := mul_le_mul_of_nonneg_right (h₂.trans h₃) (by positivity : 0 ≤ 3*(C*9))
  have h₅ : remaining (R n) A B Z ≤
      2 * (2 * (Sweep.box (512*(K*r))).card * M + 1) := by
    have hu := (hfix (A \ Z) sdiff_subset).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right h₁ hm) 1)
    exact (micro hv ha hb hd (show Z ⊆ U n from records_sub ha)).trans
      (mul_le_mul_of_nonneg_left hu zero_le_two)
  have h₆ := le_mul_of_one_le_right
    (by positivity : 0 ≤ (2:ℝ) * (2 * (Sweep.box (512*(K*r))).card * M + 1))
    (le_add_of_nonneg_right (log_nonneg (by linarith only [hl] : 1 ≤ 2+L)) :
      (1:ℝ) ≤ 1 + log (2 + L))
  refine hh.trans ((add_le_add (h₅.trans h₆) h₄).trans_eq ?_)
  unfold price r
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Tip
end
