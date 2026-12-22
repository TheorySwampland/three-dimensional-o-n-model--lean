module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Distance

/-! Read the finite occupation law in the original spin units. For an
odd moment the comparison to the whole free state is made only on
the numerator, before division by the finite two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY Arm Sector
open Dipole (corr mixed)
open Dipole.Label (Far)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos free_at_chi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ S : Finset Site} {m l : ℕ} {B : ℝ}

def SeparatedCharge (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : Site)
    (S : Finset Site) (m l : ℕ) (B : ℝ) : Prop :=
  ∀ X Y : List Site, X.length + Y.length = m → X.length + 1 = Y.length →
    (∀ z ∈ X++Y, z ∈ S) → (X++Y).Pairwise (Far l) →
      corr ν ((labels X / labels Y)^2 * (evaluation a * evaluation b)) ≤ B

local notation "g" => freeGraph betaChi_pos.le Λ
local notation "σ" => freeLaw betaChi Λ

theorem full (hν : IsFreeBoundaryState betaChi ν) (p : Charge ↥Λ) :
    XY.fourier (g).charge (g).coupling p ≤ corr ν (relabel Subtype.val p) := by
  rw [free_unique hν free_at_chi]
  have h := readings_le_free_cluster betaChi_pos.le le_rfl (Finset.Subset.refl Λ)
    eventually_subset_box (freeState_cluster betaChi) p 1
  rw [readings_charge_one,readings_charge_one,← freeGraph_fourier betaChi_pos.le,
    ← readCharge_moment] at h
  exact h

theorem free_odd (hν : IsFreeBoundaryState betaChi ν) (a b : ↥Λ) (t : Fin m → ↥Λ)
    (hm : Odd m) (ht : ∀ i, (t i).val ∈ S) (hl : Pairwise fun i j => Far l (t i).val (t j).val)
    (hb : 0 ≤ B) (h : SeparatedCharge ν a.val b.val S m l B) :
    (∫ u, ∏ i, time (t i) u ∂law g a b) ≤ B := by
  have ho : Odd (List.ofFn t).length := by rwa [List.length_ofFn]
  suffices (∫ u, ((List.ofFn t).map fun x => time x u).prod ∂law g a b) ≤ B by
    simpa only [List.map_ofFn,List.prod_ofFn,Function.comp_apply] using this
  refine odd _ a b _ ho hb fun X Y hp he => (full hν _).trans ?_
  rw [map_mul,map_pow,map_div,relabel_labels,relabel_labels,map_mul,relabel_evaluation,
    relabel_evaluation]
  have hv := hp.map Subtype.val
  rw [List.map_append,List.map_ofFn] at hv
  refine h _ _ ?_ ?_ ?_ ?_
  · have hn := hp.length_eq
    rw [List.length_append,List.length_ofFn] at hn
    simpa only [List.length_map] using hn.symm
  · simpa only [List.length_map] using he
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hv.mem_iff.mpr hz)
    exact ht i
  · exact hv.pairwise (List.pairwise_ofFn.mpr fun _ _ hij => hl hij.ne) (fun h => h.symm)

theorem free_total (a b : ↥Λ) (ha : a.val = 0) :
    response g 1 a b = spinTwoPoint σ b.val := by
  rw [freeGraph_response,ha,spinTwoPoint]

theorem free_first (a b x : ↥Λ) (ha : a.val = 0) :
    (∫ h, time x h ∂law g a b) = visitMoment σ x.val b.val / 2 := by
  rw [first,freeGraph_visitMoment _ a b x ha]

theorem free_second (a b x y : ↥Λ) (ha : a.val = 0) :
    mixed σ y.val x.val 0 b.val / 4 -
      spinTwoPoint σ b.val * (fourPoint σ y.val y.val x.val x.val / 2) ≤
        ∫ h, time x h * time y h ∂law g a b := by
  have h := second g a b x y
  rw [free_total a b ha,residual_one,residual_one,Current.monomial_mul,Current.monomial_mul,charge_unit,
    charge_unit,charge_double,charge_double,← Current.fourier_inv _ _
      (evaluation b * evaluation x ^ 2 / (evaluation a * evaluation y ^ 2)),
    inv_div,← Current.fourier_inv _ _ (evaluation x ^ 2 / evaluation y ^ 2),inv_div] at h
  have he : evaluation a * evaluation y ^ 2 / (evaluation b * evaluation x ^ 2) =
      evaluation y ^ 2 / evaluation x ^ 2 * (evaluation a / evaluation b) := by
    rw [div_mul_div_comm,mul_comm (evaluation y ^ 2),mul_comm (evaluation x ^ 2)]
  rw [he,freeGraph_fourier,← readCharge_moment,map_mul,map_div,map_pow,map_pow,
    relabel_evaluation,relabel_evaluation,map_div,relabel_evaluation,relabel_evaluation,
    ha,sq (evaluation y),sq (evaluation x),freeGraph_fourPoint] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation
end
