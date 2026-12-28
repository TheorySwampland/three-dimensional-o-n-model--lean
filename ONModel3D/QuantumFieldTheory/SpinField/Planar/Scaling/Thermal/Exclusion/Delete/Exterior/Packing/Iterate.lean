module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Derivative
public import Mathlib.Analysis.Calculus.MeanValue

/-! An explicit comparison function carries the finite expansion
through every order. At the empty tuple its error tends to zero, even
if the coarse bound depends arbitrarily on the external test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] {s : List (E × ι)} {c B A δ a b t : ℝ} {M : ℕ}
    {G : List (E × ι) → ℝ → F}

theorem Hierarchy.fence (h : Hierarchy ν c A δ a b G)
    (hc : Geometry ν c B M) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : δ*A*rate c B M < 1)
    (n : ℕ) (hs : History c s) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖G s t‖ ≤ density A s * barrier a b (δ*A*rate c B M) (sites s).card n t := by
  let q := δ*A*rate c B M
  have hq : 0 ≤ q := mul_nonneg (mul_nonneg hδ hA)
    (rate_pos hc.positive hc.bound M).le
  induction n generalizing s t with
  | zero =>
    exact (h.rough s hs t ht).trans (mul_le_mul_of_nonneg_left
      (barrier_start ha _ hq hu ht _) (density_nonneg hA _))
  | succ n ih =>
    let m := (sites s).card
    let V (u : ℝ) := density A s * barrier a b q m (n+1) u
    let D (u : ℝ) := density A s * ((m+1)*q*barrier a b q (m+1) n u)
    have hv (u) (hu' : u ∈ Set.Icc (0:ℝ) 1) : HasDerivAt V (D u) u :=
      (barrier_deriv a b hq hu hu' m n).const_mul _
    have hg (u) (hu' : u ∈ Set.Icc (0:ℝ) 1) : ‖deriv (G s) u‖ ≤ D u := by
      refine h.derivative hc hs hu' hA hδ (barrier_nonneg ha hb hq hu hu' (m+1) n) ?_
      intro y hy j
      have he := ih (s := (y,j)::s) (show History c ((y,j)::s) from ⟨hs,hy⟩) hu'
      rwa [sites_cons,Finset.card_insert_of_notMem (hy.new hc.positive)] at he
    have hi : ‖G s 0‖ ≤ V 0 := by
      rw [show V 0 = density A s * a by unfold V; rw [barrier_zero]]
      exact h.initial s hs
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f' := deriv (G s)) (B' := D)
      (fun _ hx => (h.differentiable hs hx).continuousAt.continuousWithinAt)
      (fun _ hx => (h.differentiable hs (Set.Ico_subset_Icc_self hx)).hasDerivAt.hasDerivWithinAt)
      hi (fun u hx => (hv u hx).continuousAt.continuousWithinAt)
      (fun u hx => (hv u (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (fun u hx => hg u (Set.Ico_subset_Icc_self hx)) ht

theorem Hierarchy.bound (h : Hierarchy ν c A δ a b G)
    (hc : Geometry ν c B M) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : δ*A*rate c B M < 1) :
    ‖G [] 1‖ ≤ a / (1-δ*A*rate c B M) := by
  have hq := mul_nonneg (mul_nonneg hδ hA) (rate_pos hc.positive hc.bound M).le
  refine ge_of_tendsto' (barrier_limit a b hq hu) fun n => ?_
  have ht := h.fence hc hA hδ ha hb hu n (s := []) (by trivial)
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [density,sites,List.map_nil,List.toFinset_nil,Finset.card_empty,
    price,Finset.prod_empty,pow_zero,one_mul] using ht

theorem Hierarchy.twice (h : Hierarchy ν c A δ a b G)
    (hc : Geometry ν c B M) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : δ*A*rate c B M ≤ 1/2) :
    ‖G [] 1‖ ≤ 2*a := by
  refine (h.bound hc hA hδ ha hb (hu.trans_lt (by norm_num))).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left hu ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
