module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Volume
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reading a set cell by cell

A set of bounded size at the given scale is a union of a fixed number of
small cells. The information density of the set is the sum of the
densities of the cells, so its moments are bounded by those of the cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open Prior (point score)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J P P' Q : Finset Site} {x y : Site}
    {l K : ℝ} {ι : Type*}

/-- Integer coordinates of the cell of side l that contains the site. -/
def cell (l : ℝ) (x : Site) : Site := fun i => ⌊(x i : ℝ)/l⌋

/-- All cells that can meet a ball of radius K·l. -/
def cells (K : ℕ) : Finset Site := box (K+1)

theorem cell_mem {K : ℕ} (hl : 0 < l) (hx : ‖x‖ ≤ K*l) : cell l x ∈ cells K := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h := norm_le_pi_norm x i
  rw [Int.norm_eq_abs] at h
  have h' := abs_le.mp (h.trans hx)
  constructor
  · refine Int.le_floor.mpr ((le_div_iff₀ hl).mpr ?_)
    push_cast
    linarith only [h'.1,hl]
  have h₁ : ⌊(x i : ℝ)/l⌋ ≤ (K:ℤ) := Int.floor_le_iff.mpr ((div_lt_iff₀ hl).mpr (by
    push_cast
    linarith only [h'.2,hl]))
  change ⌊(x i : ℝ)/l⌋ ≤ _
  push_cast
  linarith only [h₁]

theorem cell_near (hl : 0 < l) (h : cell l x = cell l y) : ‖x - y‖ ≤ l := by
  refine (pi_norm_le_iff_of_nonneg hl.le).mpr fun i => ?_
  have hi : ⌊(x i : ℝ)/l⌋ = ⌊(y i : ℝ)/l⌋ := congrFun h i
  have h₁ := Int.abs_sub_lt_one_of_floor_eq_floor hi
  rw [← sub_div,abs_div,abs_of_pos hl,div_lt_one hl] at h₁
  rw [Pi.sub_apply,Int.norm_eq_abs,Int.cast_sub]
  exact h₁.le

theorem point_union (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P P' Q : Finset Site)
    (σ : SpinConfiguration 2) :
    point ν J (P ∪ P') Q σ = point ν J P Q σ + point ν (J ∪ P) P' Q σ := by
  simp only [point,Finset.union_assoc]
  ring

theorem point_swap (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P Q : Finset Site)
    (σ : SpinConfiguration 2) : point ν J P Q σ = point ν J Q P σ := by
  simp only [point,Finset.union_right_comm J P Q]
  ring

/-- Some finite family of densities, each belonging to one cell and one
prior record, dominates the density of the whole set. -/
theorem point_cells [DecidableEq ι] (ν : ProbabilityMeasure (SpinConfiguration 2))
    (J P Q : Finset Site) (L : Finset ι) (c : Site → ι) (hc : ∀ x ∈ P, c x ∈ L) (hd : Disjoint P J) :
    ∃ I : ι → Finset Site, (∀ k ∈ L, J ⊆ I k ∧ I k ⊆ J ∪ P ∧ Disjoint (P.filter (c · = k)) (I k)) ∧
      ∀ σ, |point ν J P Q σ| ≤ ∑ k ∈ L, |point ν (I k) (P.filter (c · = k)) Q σ| := by
  suffices h : ∀ L' ⊆ L, ∃ I : ι → Finset Site,
      (∀ k ∈ L', J ⊆ I k ∧ I k ⊆ J ∪ P ∧ Disjoint (P.filter (c · = k)) (I k)) ∧
      ∀ σ, |point ν J (P.filter (c · ∈ L')) Q σ| ≤
        ∑ k ∈ L', |point ν (I k) (P.filter (c · = k)) Q σ| by
    have hp : P.filter (c · ∈ L) = P := Finset.filter_true_of_mem hc
    simpa only [hp] using h L (Finset.Subset.refl L)
  intro L'
  induction L' using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => ∅,by simp,fun σ => ?_⟩
    simp [point]
  | @insert q L' hq ih =>
    intro hL
    obtain ⟨I,hI,hs⟩ := ih ((Finset.subset_insert _ _).trans hL)
    have he : P.filter (c · ∈ insert q L') = P.filter (c · ∈ L') ∪ P.filter (c · = q) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_union]
      tauto
    have hk (k) (hk : k ∈ L') : k ≠ q := fun h => hq (h ▸ hk)
    refine ⟨Function.update I q (J ∪ P.filter (c · ∈ L')),fun k hk' => ?_,fun σ => ?_⟩
    · rcases Finset.mem_insert.mp hk' with rfl|hk'
      · rw [Function.update_self]
        refine ⟨Finset.subset_union_left,Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.filter_subset _ _),Finset.disjoint_union_right.mpr
            ⟨hd.mono_left (Finset.filter_subset _ _),Finset.disjoint_left.mpr fun x hx hy => ?_⟩⟩
        exact hq ((Finset.mem_filter.mp hx).2 ▸ (Finset.mem_filter.mp hy).2)
      rw [Function.update_of_ne (hk k hk')]
      exact hI k hk'
    rw [he,point_union,Finset.sum_insert hq,Function.update_self,add_comm]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((hs σ).trans_eq ?_))
    exact Finset.sum_congr rfl fun k hk' => by rw [Function.update_of_ne (hk k hk')]

/-- A sum of N functions with a common moment bound. -/
theorem moment_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (L : Finset ι) (f : ι → Ω → ℝ)
    {g : Ω → ℝ} {p C : ℝ} {N : ℕ} (hp : 1 < p) (hC : 0 ≤ C) (hN : L.card ≤ N)
    (hi : ∀ k ∈ L, Integrable (fun ω => |f k ω|^p) μ) (hf : ∀ k ∈ L, (∫ ω, |f k ω|^p ∂μ) ≤ C)
    (hg : ∀ ω, 0 ≤ g ω) (hh : ∀ ω, g ω ≤ ∑ k ∈ L, |f k ω|) :
    (∫ ω, g ω^p ∂μ) ≤ (N * (1+C))^p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hb : (∫ ω, g ω^p ∂μ) ≤ ∫ ω, (L.card:ℝ)^(p-1) * ∑ k ∈ L, |f k ω|^p ∂μ := by
    refine integral_mono_of_nonneg (.of_forall fun ω => Real.rpow_nonneg (hg ω) _)
      ((integrable_finsetSum _ hi).const_mul _) (.of_forall fun ω => ?_)
    exact (Real.rpow_le_rpow (hg ω) (hh ω) hp₀.le).trans
      (Real.rpow_sum_le_const_mul_sum_rpow _ _ hp.le)
  rw [integral_const_mul,integral_finsetSum _ hi] at hb
  refine hb.trans ?_
  have h₁ : (∑ k ∈ L, ∫ ω, |f k ω|^p ∂μ) ≤ L.card*C :=
    (Finset.sum_le_sum hf).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
  rcases Nat.eq_zero_or_pos L.card with h₀|h₀
  · rw [h₀,Nat.cast_zero,Real.zero_rpow (by linarith only [hp]),zero_mul]
    positivity
  have h₀' : 0 < (L.card:ℝ) := Nat.cast_pos.mpr h₀
  have h₂ : C ≤ (1+C)^p := (show C ≤ 1+C by linarith only).trans
    (Real.self_le_rpow_of_one_le (by linarith only [hC]) hp.le)
  calc
    _ ≤ (L.card:ℝ)^(p-1) * (L.card*C) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = (L.card:ℝ)^p * C := by
      rw [← mul_assoc,← Real.rpow_add_one h₀'.ne',sub_add_cancel]
    _ ≤ (N:ℝ)^p * (1+C)^p := mul_le_mul (Real.rpow_le_rpow h₀'.le (Nat.cast_le.mpr hN) hp₀.le)
      h₂ hC (by positivity)
    _ = _ := (Real.mul_rpow (Nat.cast_nonneg _) (by linarith only [hC])).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
