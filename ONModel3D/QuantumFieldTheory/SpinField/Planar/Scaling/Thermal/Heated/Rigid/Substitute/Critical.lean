module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Base

/-! At criticality a scalar centered local test can be replaced by
one multiple of the bond. Its error is bounded on every intermediate
wall and small on every wall beyond the chosen threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}


theorem outward (hν : IsFreeBoundaryState betaChi ν) (h : Dose.Transport.Flow ν k C)
    (ht : Test ν r F) (hr : k ≤ r) (hj : r ≤ j) :
    Scalar.size ν j F ≤ C * Scalar.size ν r F := by
  have h₁ := h.scalar _ _ hr hj _ ht.scalar ht.support ht.center
  rw [Scalar.size,Scalar.size,div_le_iff₀ (Unit.p_pos hν j)]
  exact h₁.trans_eq (by ring)

theorem critical (b : Base ν S hS p) (he : Budget.Eliminates ν) :
    ∃ k : ℕ, ∃ A > (0:ℝ), ∀ ε > (0:ℝ), ∃ K > 0, ∀ r n, k ≤ r → K*r ≤ n →
      ∀ F, Test ν r F → ∃ a : ℝ, |a| ≤ A * Scalar.size ν r F ∧
        ∀ j, r ≤ j → Scalar.size ν j (remove ν a F) ≤ A * Scalar.size ν r F ∧
          (n ≤ j → Scalar.size ν j (remove ν a F) ≤ ε * Scalar.size ν r F) := by
  obtain ⟨k,C,U,L,h⟩ := Scalar.bound b.free hS b.nonzero
    (b.recovers.onClusters b.free b.nonzero) (fun _ he => he.2) Current.bounded_twist
  obtain ⟨l,D,hD,hf⟩ := b.flow
  have hU := h.unit
  have hL := h.test
  let A := max (L*D) (D + L*D*U)
  have hA : 0 < A := lt_max_of_lt_left (by positivity)
  refine ⟨max k l,A,hA,fun ε hε => ?_⟩
  obtain ⟨K,hK,hc⟩ := he (ε/(D*A)) (by positivity)
  refine ⟨K,hK,fun r n hr hn F hF => ?_⟩
  have hr₁ := (le_max_left ..).trans hr
  have hr₂ := (le_max_right ..).trans hr
  have hr₀ := h.threshold.trans hr₁
  have hn₀ := (Nat.le_mul_of_pos_left r hK).trans hn
  let a := meter ν n F
  let B := Scalar.size ν r F
  have hB : 0 ≤ B := Scalar.size_nonneg ..
  have ha : |a| ≤ L * D * B :=
    (h.pair _ hr₁ _ hn₀ F hF).trans
      ((mul_le_mul_of_nonneg_left (outward b.free hf hF hr₂ hn₀) hL.le).trans_eq
        (mul_assoc L D B).symm)
  refine ⟨a,ha.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hB),?_⟩
  have hsmall (j) (hj : r ≤ j) : Scalar.size ν j (remove ν a F) ≤ A * B := by
    have hh := mul_le_mul ha (h.anchor _ (hr₁.trans hj)) (Scalar.size_nonneg ..) (by positivity)
    refine (Scalar.remove_size hF.scalar.bounded ν a j).trans
      ((add_le_add (outward b.free hf hF hr₂ hj) hh).trans ?_)
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (show D + L*D*U ≤ A from le_max_right ..) hB)
  have hbound : Budget.Envelope ν r n (remove ν a F) (A*B) := fun j hj _ k _ =>
    (hsmall j hj).trans (le_mul_of_one_le_left (by positivity) (Budget.weight_one k))
  have ht := hF.remove hr₀ a
  have hm : meter ν n (remove ν a F) = 0 := by
    rw [Scalar.meter_remove b.free hF.scalar.bounded]
    exact sub_self _
  have hs := hc r hr₀ n hn _ ht hm (A*B) (by positivity) hbound n le_rfl (by omega)
  intro j hj
  refine ⟨hsmall _ hj,fun hj' => ?_⟩
  have ht' : Test ν n (remove ν a F) := ⟨ht.scalar,
    ht.support.mono (Finset.coe_subset.mpr (Cut.box_subset (by omega))),ht.center⟩
  exact (outward b.free hf ht' (hr₂.trans hn₀) hj').trans
    ((mul_le_mul_of_nonneg_left hs hD.le).trans_eq (by unfold B; field_simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
