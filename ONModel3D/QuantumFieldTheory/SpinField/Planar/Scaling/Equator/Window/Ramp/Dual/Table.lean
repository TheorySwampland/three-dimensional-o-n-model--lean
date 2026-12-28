module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Truth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Likelihood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The centered entropy table of the actual white channels.
The independent reference law is used only in the variational formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual

open UniqueCFT.Entropy

variable {ν : Channel.State} (hν : IsFreeBoundaryState betaChi ν) (X : ℝ)

include hν in
theorem bounded : Dual.Bounded same base (law ν X) := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ j : Tag, Sum.inr j ∈ A
    · obtain ⟨j, hj⟩ := h
      obtain ⟨b, hb⟩ := ih _ (erase_ssubset hj)
      refine ⟨b + ∫ p, entry X j p ∂law ν X, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hg : Uses same (insert (Sum.inr j) (A.erase (Sum.inr j))) u.f := by
        rwa [insert_erase hj]
      apply (upper_increment ν X u hg (notMem_erase _ _)).trans
      exact add_le_add (hb ⟨_, (noiseReset j).uses (u := u) hg, rfl⟩) le_rfl
    · have ha : A ⊆ truth (sites A) := by
        rintro (i|j) hi
        · exact (mem_truth _ _).mpr (mem_image_of_mem (Sum.elim id Prod.fst) hi)
        · exact False.elim (h ⟨j, hi⟩)
      refine ⟨∫ p, trueLog ν (sites A) p ∂law ν X, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (truth_density X hν (sites A)).bound u (hu.mono ha)

def charge (ν : Channel.State) (X : ℝ) : Label → ℝ
  | Sum.inl _ => 0
  | Sum.inr j => ∫ p, entry X j p ∂law ν X

def H (ν : Channel.State) (X : ℝ) (A : Finset Label) :=
  (∑ i ∈ A, charge ν X i) - cost same base (law ν X) A

include hν in
theorem submodular : Submodular (H ν X) := by
  have hs := independent.submodular (bounded hν X)
  intro A B
  have hm := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := charge ν X)
  unfold H
  linarith only [hm, hs A B]

include hν in
theorem marginal (A : Finset Site) : H ν X (truth A) = Layer.marginalEntropy ν A := by
  have h : ∑ i ∈ truth A, charge ν X i = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    rfl
  rw [H, h, truth_value X hν, zero_sub, neg_neg]

include hν in
theorem known (A : Finset Label) (i : Site) (v : ℝ) (hi : Sum.inl i ∈ A) :
    H ν X (insert (Sum.inr (i, v)) A) = H ν X A := by
  let j : Tag := (i, v)
  by_cases hj : Sum.inr j ∈ A
  · exact congrArg _ (insert_eq_of_mem hj)
  have hb := bounded hν X
  have he : cost same base (law ν X) (insert (Sum.inr j) A) = cost same base (law ν X) A +
      ∫ p, entry X j p ∂law ν X := by
    apply le_antisymm _ (lower_increment ν X hb hi hj)
    apply cost_le
    intro u hu
    exact (upper_increment ν X u hu hj).trans
      (add_le_add (hb.le_cost (u := (noiseReset j).averaged u)
        ((noiseReset j).uses (u := u) hu)) le_rfl)
  change H ν X (insert (Sum.inr j) A) = _
  rw [H, H, he, sum_insert hj, charge]
  ring

/-- Simultaneous entropy table on all finite collections of spins and
independent Gaussian readings. -/
def table (h : IsFreeBoundaryState betaChi ν) (x : ℝ) : Table ν where
  H := H ν x
  ssa := submodular h x
  marginal := marginal h x
  noise := known h x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White
end
