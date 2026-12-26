module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Definition

/-! A finite cover by small spherical caps. Normalize the nonnegative
distance cutoffs so that their squares add to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

open Finset

variable {δ : ℝ}

structure Cover (N : ℕ+) (δ : ℝ) where
  pos : 0 < δ
  centers : Finset (Spin N)
  near : ∀ x : Spin N, ∃ a : centers, dist x a.val < δ/2

theorem exists_cover (N : ℕ+) (hδ : 0 < δ) : Nonempty (Cover N δ) := by
  obtain ⟨s,_,hf,hs⟩ := (isCompact_univ (X := Spin N)).finite_cover_balls (half_pos hδ)
  refine ⟨⟨hδ,hf.toFinset,fun x => ?_⟩⟩
  obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨a,hf.mem_toFinset.mpr ha⟩,hx⟩

namespace Cover

variable (p : Cover N δ)

def bump (a : p.centers) (x : Spin N) := max (δ - dist x a.val) 0

def denom (x : Spin N) := Real.sqrt (∑ a : p.centers, p.bump a x ^ 2)

theorem bump_nonneg (a : p.centers) (x : Spin N) : 0 ≤ p.bump a x := le_max_right _ _

theorem continuous_bump (a : p.centers) : Continuous (p.bump a) := by
  unfold bump
  fun_prop

theorem continuous_denom : Continuous p.denom :=
  (continuous_finsetSum _ (fun a _ => (p.continuous_bump a).fun_pow 2)).sqrt

theorem denom_sq (x : Spin N) : p.denom x ^ 2 = ∑ a : p.centers, p.bump a x ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem denom_le (x : Spin N) : δ/2 ≤ p.denom x := by
  obtain ⟨a,ha⟩ := p.near x
  have h : δ/2 ≤ p.bump a x := le_trans (by linarith only [ha]) (le_max_left _ _)
  rw [denom, Real.le_sqrt (half_pos p.pos).le (sum_nonneg fun _ _ => sq_nonneg _)]
  exact (pow_le_pow_left₀ (half_pos p.pos).le h _).trans
    (single_le_sum (f := fun i => p.bump i x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a))

theorem denom_pos (x : Spin N) : 0 < p.denom x := (half_pos p.pos).trans_le (p.denom_le x)

def w (a : p.centers) : C(Spin N,ℝ) :=
  ⟨fun x => p.bump a x / p.denom x,
    (p.continuous_bump a).div p.continuous_denom fun x => (p.denom_pos x).ne'⟩

theorem w_apply (a : p.centers) (x : Spin N) : p.w a x = p.bump a x / p.denom x := rfl

theorem w_nonneg (a : p.centers) (x : Spin N) : 0 ≤ p.w a x :=
  div_nonneg (p.bump_nonneg a x) (p.denom_pos x).le

theorem w_near (a : p.centers) {x : Spin N} (hx : p.w a x ≠ 0) : dist x a.val ≤ δ := by
  by_contra! hn
  exact hx (by rw [w_apply,bump,max_eq_right (sub_nonpos.mpr hn.le),zero_div])

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
