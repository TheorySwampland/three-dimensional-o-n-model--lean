module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Scale
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Tail
import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local.Result
import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk.Exchange

/-! The truncated field-path estimate applies at any positive field
below the enlarged cap. In particular the logarithmic lower endpoint
needs no additional separation. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open Filter MeasureTheory PhaseDiagram
open Sign (period Space gap)

theorem uniform (N : ℕ+) (hN : 2 ≤ N.val) {β : ℝ} (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (r : ℕ) [NeZero r]
    (W τ ε P D : ℝ) (hW : 0 < W) (hτ : 0 < τ) (hε : 0 < ε) (hP : 0 < P) :
    ∃ B > (0:ℝ), ∀ᶠ L in Shape.widths, ∀ h : ℝ, 0 < h →
      h * Fintype.card (Space r L) ≤ Resistance.wide L →
      ∀ n : ℕ, n ≤ D * Real.log L.val → ∀ i j,
      (Ghost.law N β (period r L) h).real
        {σ | Real.exp (-W*n) ≤ Sign.field β (period r L) h σ j ∧
          ε*(n:ℝ)^7 < gap β (period r L) h τ n i j σ} ≤
        B * Real.exp (-P*n) := by
  let b : Fin N := ⟨1,hN⟩
  have hb : b ≠ 0 := fun e => one_ne_zero (congrArg Fin.val e)
  let δ := ε / 1000000
  have hδ : 0 < δ := by unfold δ; positivity
  have hε' : 1000000 * δ ≤ ε := by unfold δ; linarith
  obtain ⟨d,n₀,C,κ,hd,_,hκ,hl⟩ :=
    Local.result N hN hβ hm b δ τ (P+W) hδ hτ (add_pos hP hW)
  obtain ⟨m,hm'⟩ := exists_nat_gt (d*C/δ)
  let J := max (max n₀ d) m
  let B := max (Real.exp (P*J)) (3000/ε)
  refine ⟨B,lt_max_of_lt_left (Real.exp_pos _),?_⟩
  filter_upwards [eventual_chart r D,eventual_small r hκ] with L he hu h hh hw n hn i j
  rcases le_total n J with hsmall|hlarge
  · refine measureReal_le_one.trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le))
    rw [← Real.exp_add,Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsmall) hP.le]
  have ht : d*C ≤ δ*n := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp (hm'.le.trans (Nat.cast_le.mpr (by unfold J at hlarge; omega)))
  have hp := he n hn
  have hp' : Set.InjOn (period r L) (box (5*n) : Set Site) :=
    hp.mono (Finset.coe_subset.mpr ((Pressure.box_succ _).trans (Pressure.box_succ _)))
  have hx := hl n (by unfold J at hlarge; omega) (period r L) hp h hh (hu h hw) i
  exact (tail hβ hh hτ hp' hd (by unfold J at hlarge; omega) ht hδ hε'
    (Disk.compare hβ hb) hx j).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.exp_pos _).le)

theorem wide (N : ℕ+) (hN : 2 ≤ N.val) {β : ℝ} (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (r : ℕ) [NeZero r] :
    Resistance.Depleted N β r Resistance.wide := by
  intro W τ ε P D hW hτ hε hP _
  obtain ⟨B,hB,h⟩ := uniform N hN hβ hm r W τ ε P D hW hτ hε hP
  refine ⟨1,B,one_pos,hB,?_⟩
  filter_upwards [h] with L he h hh ht n _ hn
  exact he h hh ht.2 n hn

theorem result (N : ℕ+) (hN : 2 ≤ N.val) {β : ℝ} (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (r : ℕ) [NeZero r] :
    Sign.Depletion N β r :=
  (wide N hN hβ hm r).narrow

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
