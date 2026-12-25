module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Orthogonal planes turned together by one angle increase the pressure of a
long prism by at most the rate of a single plane, moderate.md, section 8, item 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open Filter MeasureTheory LeeYang PhaseDiagram
open Large (action prismMap uniform rate side tendsto_side)
open Large.Plane (familyRatio)
open Large.Charge
open scoped Topology

variable {N : ℕ+} {β : ℝ} {r : ℕ}

private theorem ratio_eventually (hN : 2 * r ≤ N.val) (hN3 : 3 ≤ N.val) (hβ : 0 ≤ β)
    {i j : Fin N} (hij : i ≠ j) (M : ℕ) [NeZero M] {w ε : ℝ} (hw : w ≠ 0) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Real.log (familyRatio (pairFamily r hN) Prod.fst
      (Large.target (prismMap (m+2) M)) (fun _ => β) (action β (prismMap (m+2) M))
        fun _ => lateralTable fun _ => w) ≤
          (w^2 / 2 * M^2 * rate β i j M w + ε) * ((m:ℝ) + 2) := by
  let T : ZMod M × ZMod M → Turn N := fun _ => (pairs r hN).turn
  let W := sectionPotential N β M
  have h0 : 0 < level β T (fun _ => w) W := level_pos hβ _ _ _
  have hz : level β T 0 W = sectionLevel β hij M 0 := level_zero_congr β _ _ _
  have h1 := Real.log_le_log h0 (pairing_level_le (M := M) (pairs r hN) hN3 hβ hij w)
  rw [log_sectionLevel hβ hij M hw, ← hz] at h1
  have h2 := (tendsto_log_cycle hβ T (fun _ => w) W).sub (tendsto_log_cycle hβ T 0 W)
  have h3 : Real.log (level β T (fun _ => w) W) - Real.log (level β T 0 W) <
      w^2 / 2 * M^2 * rate β i j M w + ε := by
    change Real.log (level β T (fun _ => w) W) ≤ _ at h1
    linarith only [h1, hε]
  filter_upwards [h2.eventually (gt_mem_nhds h3)] with m hm
  have hm0 : (0:ℝ) < (m:ℝ) + 2 := by positivity
  rw [← sub_div, div_lt_iff₀ hm0] at hm
  rw [pairRatio_prism hN hβ M m]
  exact hm.le

/-- The planes of a family turned together by `w`. -/
theorem log_familyRatio_le (hN : 2 * r ≤ N.val) (hN3 : 3 ≤ N.val) (hβ : 0 ≤ β)
    {i j : Fin N} (hij : i ≠ j) (M : ℕ) [NeZero M] {w ε : ℝ} (hw : w ≠ 0) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Real.log (familyRatio (pairFamily r hN) Prod.fst
      (Large.target (prismMap (side m) M)) (fun _ => β) (action β (prismMap (side m) M))
        fun _ e => w * uniform e) ≤
          (w^2 / 2 * rate β i j M w + ε) * (side m * M^2) := by
  have hM : (0:ℝ) < (M:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) 2
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ _ : NeZero n, Real.log (familyRatio (pairFamily r hN) Prod.fst
      (Large.target (prismMap n M)) (fun _ => β) (action β (prismMap n M))
        fun _ e => w * uniform e) ≤
          (w^2 / 2 * rate β i j M w + ε) * (n * M^2) := by
    filter_upwards [(tendsto_sub_atTop_nat 2).eventually
      (ratio_eventually hN hN3 hβ hij M hw (mul_pos hε hM)), eventually_ge_atTop 2] with n hn h2 _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [Nat.add_sub_cancel] at hn
    rw [uniform_eq_lateral]
    refine hn.trans_eq ?_
    push_cast
    ring
  exact (tendsto_side.eventually h1).mono fun m hm => hm inferInstance

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
end
