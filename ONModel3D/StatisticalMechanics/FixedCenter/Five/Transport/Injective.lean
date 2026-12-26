module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Map
import Mathlib.Tactic.Linarith

/-! On the regular contact graph the coordinatewise maximum and minimum are
injective. The same exchange also gives monotonicity on every coordinate line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open Set MeasureTheory

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {c : ℝ → ℝ}
  {φ ψ : (ι → ℝ) → ℝ} {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)

theorem Dual.eq_of_nonpos (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    {z z' : E × E} (hz : z ∈ graph K c φ ψ) (hz' : z' ∈ graph K c φ ψ)
    (hle : ∀ i, (z.1 i - z'.1 i) * (z.2 i - z'.2 i) ≤ 0) : z = z' := by
  classical
  have hcost : cost c (z.1, z'.2) + cost c (z'.1, z.2) ≤ cost c z + cost c z' := by
    unfold cost
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hc.swap (hle i)
  have h1 := h.le z.1 (interior_subset hz.1) z'.2 (interior_subset hz'.2.1)
  have h2 := h.le z'.1 (interior_subset hz'.1) z.2 (interior_subset hz.2.1)
  have he : φ z.1 + ψ z'.2 = cost c (z.1, z'.2) := by
    linarith only [hz.2.2.1, hz'.2.2.1, hcost, h1, h2]
  apply h.injOn_snd hc hz hz'
  exact (h.forward_eq_of_mem hc hz).symm.trans
    (h.forward_eq hc hz.1 (interior_subset hz'.2.1) he hz.2.2.2.1)

private theorem nonpos_of_max_eq {x x' y y' : ℝ} (he : max x y = max x' y') :
    (x - x') * (y - y') ≤ 0 := by
  rcases le_total x x' with h|h
  · by_cases hy : y' ≤ y
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hy)
    · have : x = x' := by
        have : y < y' := lt_of_not_ge hy
        rcases max_choice x y with e|e <;> linarith [le_max_left x' y', le_max_right x' y']
      simp [this]
  · by_cases hy : y ≤ y'
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr hy)
    · have : x = x' := by
        have : y' < y := lt_of_not_ge hy
        rcases max_choice x' y' with e|e <;> linarith [le_max_left x y, le_max_right x y]
      simp [this]

theorem Dual.injOn_sup (h : Dual K (cost c) π φ ψ) (hc : Smooth c) :
    InjOn (fun z => z.1 ⊔ z.2) (graph K c φ ψ) := by
  intro z hz z' hz' e
  exact h.eq_of_nonpos hc hz hz' fun i => nonpos_of_max_eq (congrFun e i)

theorem Dual.injOn_inf (h : Dual K (cost c) π φ ψ) (hc : Smooth c) :
    InjOn (fun z => z.1 ⊓ z.2) (graph K c φ ψ) := by
  intro z hz z' hz' e
  refine h.eq_of_nonpos hc hz hz' fun i => ?_
  have e' : min (z.1 i) (z.2 i) = min (z'.1 i) (z'.2 i) := congrFun e i
  have he : max (-z.1 i) (-z.2 i) = max (-z'.1 i) (-z'.2 i) := by
    rw [max_neg_neg, max_neg_neg, e']
  nlinarith only [nonpos_of_max_eq he]

theorem Dual.injOn_point (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : InjOn (point s) (graph K c φ ψ) := by
  intro z hz z' hz' e
  refine h.eq_of_nonpos hc hz hz' fun i => ?_
  have eq : (1 - s) * (z.1 i - z'.1 i) + s * (z.2 i - z'.2 i) = 0 := by
    have he := congrFun e i
    simp only [point, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    linarith
  rcases hs.1.eq_or_lt with he|he
  · subst s
    simp at eq
    simp [eq]
  · apply nonpos_of_mul_nonpos_right _ he
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg (z.1 i - z'.1 i)),
      congrArg (fun t => (z.1 i - z'.1 i) * t) eq]

theorem Dual.strictMono_fst (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    {z z' : E × E} (hz : z ∈ graph K c φ ψ) (hz' : z' ∈ graph K c φ ψ)
    {i : ι} (he : ∀ j, j ≠ i → z.1 j = z'.1 j) (hl : z.1 i < z'.1 i) :
    z.2 i < z'.2 i := by
  by_contra! hn
  have e : z = z' := by
    refine h.eq_of_nonpos hc hz hz' fun j => ?_
    by_cases e : j = i
    · subst j
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le) (sub_nonneg.mpr hn)
    · simp [he j e]
  exact hl.ne (congrArg (fun u => u.1 i) e)

theorem Dual.strictMono_snd (h : Dual K (cost c) π φ ψ) (hc : Smooth c)
    {z z' : E × E} (hz : z ∈ graph K c φ ψ) (hz' : z' ∈ graph K c φ ψ)
    {i : ι} (he : ∀ j, j ≠ i → z.2 j = z'.2 j) (hl : z.2 i < z'.2 i) :
    z.1 i < z'.1 i := by
  by_contra! hn
  have e : z = z' := by
    refine h.eq_of_nonpos hc hz hz' fun j => ?_
    by_cases e : j = i
    · subst j
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) (sub_nonpos.mpr hl.le)
    · simp [he j e]
  exact hl.ne (congrArg (fun u => u.2 i) e)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
