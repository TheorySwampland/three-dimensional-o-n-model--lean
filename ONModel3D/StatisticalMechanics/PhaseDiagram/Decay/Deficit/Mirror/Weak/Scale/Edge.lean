module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Scale.Cut

/-! Only a single power of the lattice ratio per endpoint is spent on edges recorded above the first scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

namespace Range
variable (h : Range P W X J)

include h in
theorem edge (hl : l ∈ Icc 1 P.J) (e f : ℕ) (hh : l ≤ J → e = f) :
    (P.L/P.M^l)^(P.ε*e) ≤ (P.M:ℝ)^e * if l ≤ J then (W/P.M^l)^((1/10^6:ℝ)*f) else 1 := by
  have hv := h.positive
  have hL := h.width.trans h.width_le
  have hw := h.width
  have he := (one_le_div (by positivity : 0 < (P.M:ℝ)^l)).mpr
    (h.large.low_at (mem_Icc.mp hl).2)
  rw [Real.rpow_mul_natCast (by positivity),← max_eq_right he]
  change (P.ratio l ^ P.ε)^e ≤ _
  have h₁ := zero_le_one.trans (P.one_ratio l)
  split
  · rename_i hj
    rw [← hh hj,Real.rpow_mul_natCast (by positivity)]
    exact (pow_le_pow_left₀ (by positivity) (h.small_cut (mem_Icc.mpr ⟨(mem_Icc.mp hl).1,hj⟩)) _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.large.base.le))
  · rename_i hj
    rw [mul_one]
    exact pow_le_pow_left₀ (by positivity) (h.late_cut (lt_of_not_ge hj) (mem_Icc.mp hl).2) _

variable [Fintype ι] {u : State ι}

include h in
theorem edges {K : Frame ι} (hd : Family D) (hs : Reach K 0 P.J (initial D) t s)
    (he : ∀ l ≤ J, s.edge l = u.edge l) :
    ∏ l ∈ Icc 1 P.J, (P.L/P.M^l)^(P.ε*s.edge l) ≤
      (P.M:ℝ)^Fintype.card ι * ∏ l ∈ Icc 1 J, (W/P.M^l)^((1/10^6:ℝ)*u.edge l) := by
  have hv := h.positive
  have hL := h.width.trans h.width_le
  have hw := h.width
  have hh : ∑ l ∈ Icc 1 P.J, s.edge l ≤ Fintype.card ι :=
    (sum_le_sum_of_subset (show Icc 1 P.J ⊆ Finset.range (P.J+1) from
      fun _ hl => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hl).2))).trans (Model.edge_total hd hs)
  refine (prod_le_prod₀ (fun l _ => by positivity) fun l hl => h.edge hl _ _ (he l)).trans ?_
  have h₀ : (Icc 1 P.J).filter (· ≤ J) = Icc 1 J := by
    have := h.stages; ext; simp; omega
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← prod_filter,h₀]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.large.base.le hh)
    (prod_nonneg fun _ _ => by positivity)

end Range

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
