module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result
import Mathlib.Tactic.FinCases

/-! Inside the thin strip, one of the two legs to the source and to
the mirror has length at least R/2. The sink is always at least R away.
Only the source leg inside the much smaller cube needs to be summed
without using the axial estimate at l. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior

open NonGaussian Bridge.Prediction Threshold Scaling.Endpoint
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {ν : State} {R l : ℕ} {y : Site} {U V : ℝ}

theorem strip_card (hR : 1 ≤ R) (hl : 1 ≤ l) :
    (((box R).filter fun y => transverse y ≤ l).card : ℝ) ≤ 27 * R * (l : ℝ)^2 := by
  let L (i : Fin 3) : ℕ := if i = 0 then R else l
  let T := Fintype.piFinset fun i => Finset.Icc (-(L i : ℤ)) (L i)
  have h : ((box R).filter fun y => transverse y ≤ l) ⊆ T := by
    intro y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    rw [transverse,max_le_iff] at h
    fin_cases i
    · exact (box_mem_iff y R).mp hy 0
    · change -(l : ℤ) ≤ y 1 ∧ y 1 ≤ l
      omega
    · change -(l : ℤ) ≤ y 2 ∧ y 2 ≤ l
      omega
  have hc : T.card = (2*R+1)*(2*l+1)*(2*l+1) := by
    have hi (r : ℕ) : ((r : ℤ)+1-(-↑r)).toNat = 2*r+1 := by omega
    simp only [T,Fintype.card_piFinset,Int.card_Icc,hi,Fin.prod_univ_three]
    rfl
  refine (Nat.cast_le.mpr (Finset.card_le_card h)).trans ?_
  rw [hc]
  have hm : (2*R+1)*(2*l+1)*(2*l+1) ≤ (3*R)*(3*l)*(3*l) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  refine (Nat.cast_le.mpr hm).trans_eq ?_
  push_cast
  ring

private theorem visit_pair (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (y : Site) :
    visit ν R y ≤ 2 * twoPoint ν (y - sink R) * twoPoint ν y := by
  have h : 0 ≤ Bridge.deficit ν 0 (sink R) y y := by
    rw [StatisticalMechanics.free_unique hν free_at_chi]
    exact Bridge.deficit_nonneg betaChi_pos.le _ _ _ _
  rw [Bridge.deficit,sub_zero,← twoPoint_eq] at h
  unfold visit
  linarith only [h]

private theorem source_mirror (hν : IsFreeBoundaryState betaChi ν)
    (hu : axial ν l ≤ U) (hv : axial ν (R/2) ≤ V) (e : Side) (hd : l < depth R e y) :
    twoPoint ν (mirror R e y - y) * twoPoint ν y ≤
      V * ((if y ∈ box l then twoPoint ν y else 0) + U) := by
  have hu' := (axial_nonneg hν _).trans hu
  have hv' := (axial_nonneg hν _).trans hv
  by_cases hy : y ∈ box (R/2)
  · have hm : R/2 ≤ depth R e y := by
      have h := (box_mem_iff y _).mp hy e.1
      simp only [depth,level,Pi.zero_apply,zero_add]
      split <;> omega
    refine mul_le_mul ((mirror_le hν R e y).trans ((axial_antitone hν hm).trans hv))
      ?_ (twoPoint_nonneg hν _) hv'
    split
    · exact le_add_of_nonneg_right hu'
    · rename_i hy'
      rw [zero_add]
      exact (twoPoint_le_axial_of_notMem hν hy').trans hu
  · rw [mul_comm]
    refine mul_le_mul ((twoPoint_le_axial_of_notMem hν hy).trans hv)
      (le_add_of_nonneg_of_le ?_ ?_) (twoPoint_nonneg hν _) hv'
    · split
      · exact twoPoint_nonneg hν _
      · exact le_rfl
    exact (mirror_le hν R e y).trans ((axial_antitone hν hd.le).trans hu)

theorem strip_point (hν : IsFreeBoundaryState betaChi ν)
    (hu : axial ν l ≤ U) (hv : axial ν (R/2) ≤ V) (e : Side) (hy : y ∈ box R) :
    (if l < depth R e y ∧ transverse y ≤ l then
      twoPoint ν (mirror R e y - y) * visit ν R y else 0) ≤
        2 * V^2 * ((if y ∈ box l then twoPoint ν y else 0) +
          (if transverse y ≤ l then U else 0)) := by
  have hu' := (axial_nonneg hν _).trans hu
  have hv' := (axial_nonneg hν _).trans hv
  have hp := twoPoint_nonneg hν y
  split
  · rename_i h
    rw [ite_eq_left h.2]
    have hs : twoPoint ν (y - sink R) ≤ V := by
      refine (twoPoint_le_axial hν _ 0).trans ((axial_antitone hν ?_).trans hv)
      have h₀ := (box_mem_iff y R).mp hy 0
      rw [Pi.sub_apply,sink,Pi.single_eq_same]
      omega
    have hm := source_mirror hν hu hv e h.1
    refine (mul_le_mul_of_nonneg_left (visit_pair hν R y) (twoPoint_nonneg hν _)).trans ?_
    rw [show ∀ a b c : ℝ, a * (2 * b * c) = 2 * b * (a * c) from fun _ _ _ => by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hs zero_le_two) hm
      (mul_nonneg (twoPoint_nonneg hν _) hp) (by positivity)).trans_eq (by ring)
  · split_ifs <;> positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior
