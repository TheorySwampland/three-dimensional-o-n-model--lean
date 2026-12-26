module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Path.Envelope
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Dual
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Cost

/-! The convex positive part of a translated square and its fourth-order comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

open Split Transport
variable {U W : (V → ℝ) → ℝ} {t a k L D : ℝ}

def shift (k z : ℝ) := (max (z-k) 0)^2

theorem shift_convex (k : ℝ) : ConvexOn ℝ Set.univ (shift k) :=
  (((convexOn_id convex_univ).sub (concaveOn_const k convex_univ)).sup
    (convexOn_const 0 convex_univ)).pow (fun _ _ => le_max_right _ _) 2

theorem cost_convex {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) :
    ConvexOn ℝ Set.univ (cost (ι := V) c) := by
  refine ⟨convex_univ,fun x _ y _ a b ha hb hab => ?_⟩
  simp only [cost,smul_eq_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hi := hc.2 (Set.mem_univ (x.1 i-x.2 i)) (Set.mem_univ (y.1 i-y.2 i)) ha hb hab
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd] at hi ⊢
  convert hi using 2
  ring

theorem cost_lip (d : V → ℝ) (k : ℝ) :
    ∃ L, LipschitzOnWith L (cost (shift k)) (Set.Icc 0 d ×ˢ Set.Icc 0 d) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod isCompact_Icc)
    (cost_convex (shift_convex k)).locallyLipschitz.locallyLipschitzOn

theorem shift_fourth (hk : 0 ≤ k) (z : ℝ) : k^2 * shift k z ≤ z^4 := by
  unfold shift
  rcases le_total z k with hz | hz
  · rw [max_eq_right (sub_nonpos.mpr hz)]
    simp [show 0 ≤ z^4 by positivity]
  rw [max_eq_left (sub_nonneg.mpr hz),← mul_pow,show z^4 = (z^2)^2 by ring]
  exact pow_le_pow_left₀ (mul_nonneg hk (sub_nonneg.mpr hz))
    (by nlinarith only [sq_nonneg (z-k),mul_nonneg hk (hk.trans hz)]) _

theorem shift_inc (hk : 0 ≤ k) {x y z r : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) :
    shift k (x-y) ≤ shift k (z-r) + 2 * (max (x-z) 0 + max (r-y) 0) := by
  have ha := le_max_left (x-z) 0
  have hb := le_max_left (r-y) 0
  have hc := add_nonneg (le_max_right (x-z) 0) (le_max_right (r-y) 0)
  unfold shift
  rcases le_total (x-y-k) 0 with h|h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (max (z-r-k) 0)]
  rw [max_eq_left h]
  nlinarith only [sq_nonneg (x-y-k-max (z-r-k) 0),
    mul_le_mul_of_nonneg_left (show x-y-k-max (z-r-k) 0 ≤
      max (x-z) 0 + max (r-y) 0 by linarith [le_max_left (z-r-k) 0]) h,
    mul_le_mul_of_nonneg_right (show x-y-k ≤ 1 by linarith) hc]

theorem cap_fourth (h : Box d) (hk : 0 ≤ k) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ w ∈ Set.Icc 0 d, ∀ y ∈ Set.Icc 0 d, f w + g y ≤ cost (shift k) (w,y))
    (z r : V → ℝ) :
    k^2 * (2 * cap d f z + 2 * cap d (fun x => g (d-x)) (d-r)) ≤ ∑ i, (z i - r i)^4 := by
  obtain ⟨w,hw,y,hy,he⟩ := pair_cap h hf hg hfg z r
  have ht : cost (shift k) (w,y) ≤ cost (shift k) (z,r) + 2 * (length w z + length r y) := by
    unfold cost length
    rw [← sum_add_distrib, mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ =>
      shift_inc hk ((hw.2 i).trans (h.small i)) (hy.1 i)
  refine (mul_le_mul_of_nonneg_left (he.trans (sub_le_iff_le_add.mpr ht)) (sq_nonneg k)).trans ?_
  rw [cost,mul_sum]
  exact sum_le_sum fun i _ => shift_fourth hk _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path
end
