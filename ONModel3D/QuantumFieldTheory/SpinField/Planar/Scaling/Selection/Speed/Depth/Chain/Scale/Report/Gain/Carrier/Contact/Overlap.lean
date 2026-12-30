module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Kernel
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The square of a smooth sum over a cube of cells is a sum of the
covariance against a product of autocorrelations of one coordinate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Finset
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

private theorem prod_slot (n : ℕ) (s : Site) : ∏ j, ∑ a ∈ Icc (-(n:ℤ)) n, ∑ b ∈ Icc (-(n:ℤ)) n,
    ∑ c ∈ Icc (-(n:ℤ)) n, slot n (s j-a-b-c) =
      ∑ a ∈ box n, ∑ b ∈ box n, ∑ c ∈ box n, ∏ j, slot n (s j - a j - b j - c j) := by
  simp only [prod_univ_sum]
  rfl

private theorem sum_turn (S T : Finset Site) (G : Site → Site → Site → Site → ℝ) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ s ∈ T, G a b c s = ∑ s ∈ T, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, G a b c s := by
  symm
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]

private theorem sum_place (n : ℕ) (F : Site → ℝ) :
    ∑ i : Quad n, (((box n).card:ℝ)^3)⁻¹ * F (place i) =
      ∑ s ∈ box (4*n), (∏ j, dense n (s j)) * F s := by
  have hcard : ((box n).card:ℝ) = (2*n+1)^3 := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    push_cast
    ring
  have hslot (x : Site) : (if x ∈ box n then (1:ℝ) else 0) = ∏ j, slot n (x j) := by
    by_cases hx : x ∈ box n
    · rw [ite_eq_left hx]
      exact (prod_eq_one fun j _ => ite_eq_left ((box_mem_iff _ _).mp hx j)).symm
    · rw [ite_eq_right hx]
      have h : ∃ j, ¬(-(n:ℤ) ≤ x j ∧ x j ≤ n) := by
        by_contra! h
        exact hx ((box_mem_iff _ _).mpr h)
      obtain ⟨j,hj⟩ := h
      exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm
  have hw (s : Site) : ∏ j, dense n (s j) = (((box n).card:ℝ)^3)⁻¹ *
      ∑ a ∈ box n, ∑ b ∈ box n, ∑ c ∈ box n, if s-a-b-c ∈ box n then (1:ℝ) else 0 := by
    simp only [dense,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,hslot,prod_slot,Pi.sub_apply]
    rw [hcard,inv_pow]
  have hin (a b c : ↥(box n)) : ∑ d : ↥(box n), F (a.val+b.val+c.val+d.val) =
      ∑ s ∈ box (4*n), (if s-a.val-b.val-c.val ∈ box n then (1:ℝ) else 0) * F s := by
    simp only [ite_mul,one_mul,zero_mul]
    rw [← sum_filter,sum_coe_sort (box n) fun d => F (a.val+b.val+c.val+d)]
    refine sum_nbij' (fun d => a.val+b.val+c.val+d) (fun s => s-a.val-b.val-c.val) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      refine mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun j => ?_,?_⟩
      · have h₁ := (box_mem_iff _ _).mp a.property j
        have h₂ := (box_mem_iff _ _).mp b.property j
        have h₃ := (box_mem_iff _ _).mp c.property j
        have h₄ := (box_mem_iff _ _).mp hd j
        simp only [Pi.add_apply]
        push_cast
        constructor <;> omega
      · rwa [show a.val+b.val+c.val+d-a.val-b.val-c.val = d by abel]
    · exact fun s hs => (mem_filter.mp hs).2
    · exact fun d _ => by abel
    · exact fun s _ => by abel
    · exact fun _ _ => rfl
  calc
    _ = (((box n).card:ℝ)^3)⁻¹ * ∑ a : ↥(box n), ∑ b : ↥(box n), ∑ c : ↥(box n),
        ∑ s ∈ box (4*n), (if s-a.val-b.val-c.val ∈ box n then (1:ℝ) else 0) * F s := by
      rw [← mul_sum]
      simp only [Fintype.sum_prod_type,place,hin]
    _ = (((box n).card:ℝ)^3)⁻¹ * ∑ a ∈ box n, ∑ b ∈ box n, ∑ c ∈ box n,
        ∑ s ∈ box (4*n), (if s-a-b-c ∈ box n then (1:ℝ) else 0) * F s := by
      rw [← sum_coe_sort (box n)]
      refine congrArg _ (sum_congr rfl fun a _ => ?_)
      rw [← sum_coe_sort (box n)]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_coe_sort (box n)]
    _ = _ := by
      rw [sum_turn,mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [hw,mul_assoc]
      simp only [sum_mul]

/-- The square of a smooth sum in terms of the covariance. -/
theorem square_overlap (n : ℕ) (C : Site → ℝ) :
    ∑ i : Quad n, ∑ i' : Quad n, (((box n).card:ℝ)^6)⁻¹ * C (place i' - place i) =
      ∑' e : Site, (∏ j, overlap n (e j)) * C e := by
  have hz {s : Site} (hs : s ∉ box (4*n)) : ∏ j, dense n (s j) = 0 := by
    have h : ∃ j, s j ∉ Icc (-((4*n : ℕ):ℤ)) (4*n : ℕ) := by
      by_contra! h
      exact hs ((box_mem_iff _ _).mpr fun j => mem_Icc.mp (h j))
    obtain ⟨j,hj⟩ := h
    exact prod_eq_zero (mem_univ j) (dense_zero hj)
  have h₁ : ∑ i : Quad n, ∑ i' : Quad n, (((box n).card:ℝ)^6)⁻¹ * C (place i' - place i) =
      ∑ i : Quad n, (((box n).card:ℝ)^3)⁻¹ * ∑ i' : Quad n, (((box n).card:ℝ)^3)⁻¹ *
        C (place i' - place i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i' _ => ?_
    rw [← mul_assoc,← mul_inv]
    congr 2
    ring
  have h₂ (s : Site) (hs : s ∈ box (4*n)) : ∑ u ∈ box (4*n), (∏ j, dense n (u j)) * C (u - s) =
      ∑ e ∈ box (8*n), (∏ j, dense n (s j + e j)) * C e := by
    refine sum_of_injOn (fun u => u - s) (fun u _ v _ h => sub_left_injective h) ?_ ?_ ?_
    · intro u hu
      refine (box_mem_iff _ _).mpr fun j => ?_
      have h₁ := (box_mem_iff _ _).mp hs j
      have h₂ := (box_mem_iff _ _).mp (mem_coe.mp hu) j
      push_cast at h₁ h₂ ⊢
      simp only [Pi.sub_apply]
      constructor <;> omega
    · intro e _ he
      have h : s + e ∉ box (4*n) := fun h => he ⟨s+e,mem_coe.mpr h,add_sub_cancel_left s e⟩
      have h₁ := hz h
      simp only [Pi.add_apply] at h₁
      rw [h₁,zero_mul]
    · intro u _
      simp only [Pi.sub_apply,add_sub_cancel]
  have h₀ (s : Site) := sum_place n fun u => C (u - s)
  rw [h₁,sum_place n fun s => ∑ i' : Quad n, (((box n).card:ℝ)^3)⁻¹ * C (place i' - s)]
  simp only [h₀]
  rw [sum_congr rfl fun s hs => congrArg _ (h₂ s hs)]
  simp only [mul_sum]
  rw [sum_comm]
  have h₃ (e : Site) : ∑ s ∈ box (4*n), (∏ j, dense n (s j)) * ((∏ j, dense n (s j + e j)) * C e) =
      (∏ j, overlap n (e j)) * C e := by
    simp only [← mul_assoc,← sum_mul,← prod_mul_distrib]
    congr 1
    simp only [overlap,prod_univ_sum]
    rfl
  simp only [h₃]
  refine (tsum_eq_sum fun e he => ?_).symm
  have h : ∃ j, e j ∉ Icc (-((8*n : ℕ):ℤ)) (8*n : ℕ) := by
    by_contra! h
    exact he ((box_mem_iff _ _).mpr fun j => mem_Icc.mp (h j))
  obtain ⟨j,hj⟩ := h
  rw [prod_eq_zero (mem_univ j) (overlap_zero hj),zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
