module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Low
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Compress
import Mathlib.Tactic.NoncommRing

/-! Remove a finite collection of digits by a contractive average
of finite matrix operators. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Equator.Plane (block layer mem_block)
open scoped Matrix.Norms.L2Operator

variable (β : Band)

open Matrix
open Surface.Plane.Edge (digit digit_add digit_mul digit_one digit_extend digit_bound)
open Light.Edge (average_norm average_mul_self average_local)

private def representBit (s : Finset Bit)
    (T : EuclideanSpace ℂ (Row s) →L[ℂ] EuclideanSpace ℂ (Row s)) : Whole β →L[ℂ] Whole β :=
  digit β s ((Matrix.toEuclideanCLM (n := Row s) (𝕜 := ℂ)).symm T)

private theorem representBit_mul {s : Finset Bit}
    (A B : EuclideanSpace ℂ (Row s) →L[ℂ] EuclideanSpace ℂ (Row s)) :
    representBit β s (A*B) = representBit β s A * representBit β s B := by
  rw [representBit, map_mul, digit_mul, representBit, representBit]

private theorem representBit_add {s : Finset Bit}
    (A B : EuclideanSpace ℂ (Row s) →L[ℂ] EuclideanSpace ℂ (Row s)) :
    representBit β s (A+B) = representBit β s A + representBit β s B := by
  rw [representBit, map_add, digit_add, representBit, representBit]

private theorem representBit_one (s : Finset Bit) : representBit β s 1 = 1 := by
  rw [representBit, map_one, digit_one]

private theorem representBit_norm {s : Finset Bit}
    (A : EuclideanSpace ℂ (Row s) →L[ℂ] EuclideanSpace ℂ (Row s)) :
    ‖representBit β s A‖ ≤ ‖A‖ := by
  refine (digit_bound β s _).trans_eq ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]

private theorem representBit_region {s t : Finset Bit} (h : s ⊆ t) (M : Matrix (Row s) (Row s) ℂ) :
    representBit β t (Wave.onRegion h M) = digit β s M :=
  digit_extend β h M

private def plusDigit (i : Bit) : Whole β →L[ℂ] Whole β :=
  digit β {i} (Lower.Duality.Low.averageMatrix i)

private def signDigit (i : Bit) : Whole β →L[ℂ] Whole β :=
  digit β {i} (Lower.Duality.Low.signMatrix i)

private theorem bit_relations (i : Bit) :
    ‖plusDigit β i‖ ≤ 1 ∧ ‖signDigit β i‖ ≤ 1 ∧
      plusDigit β i * plusDigit β i = plusDigit β i ∧
      plusDigit β i + signDigit β i * plusDigit β i * signDigit β i = 1 := by
  let hi := Finset.mem_singleton_self i
  have hP : representBit β {i} (Light.Edge.average hi) = plusDigit β i := by
    rw [Lower.Duality.Low.average_region, representBit_region, plusDigit]
  have hF : representBit β {i} (Lower.Duality.Low.sign hi) = signDigit β i := by
    rw [Lower.Duality.Low.sign, representBit_region, signDigit]
  refine ⟨(hP ▸ representBit_norm β (Light.Edge.average hi)).trans (average_norm hi),
    (hF ▸ representBit_norm β (Lower.Duality.Low.sign hi)).trans (Lower.Duality.Low.sign_norm hi), ?_, ?_⟩
  · simpa only [representBit_mul, hP] using congrArg (representBit β {i}) (average_mul_self hi)
  · simpa only [representBit_add, representBit_mul, representBit_one, hP, hF] using
      congrArg (representBit β {i}) (Lower.Duality.Low.average_sign hi)

private theorem erase_digit {s : Finset Bit} {i : Bit} (hi : i ∈ s)
    (M : Matrix (Row s) (Row s) ℂ) :
    ∃ N : Matrix (Row (s.erase i)) (Row (s.erase i)) ℂ, ‖N‖ ≤ ‖M‖ ∧
      digit β (s.erase i) N =
        plusDigit β i * digit β s M * plusDigit β i +
          signDigit β i * (plusDigit β i * digit β s M * plusDigit β i) * signDigit β i := by
  obtain ⟨N, hN, hPN⟩ := average_local hi M
  let A := Wave.onRegion (Finset.erase_subset i s) N
  let P := Light.Edge.average hi
  let F := Lower.Duality.Low.sign hi
  let T := Matrix.toEuclideanCLM (n := Row s) (𝕜 := ℂ) M
  have hFA : Commute F A :=
    Wave.disjoint_commute (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i s))
      (Finset.singleton_subset_iff.mpr hi) (Finset.erase_subset i s) _ _
  have h : A = P*T*P + F*(P*T*P)*F := by
    change P*T*P = A*P at hPN
    rw [hPN]
    calc
      A = A*(P + F*P*F) := by rw [show P + F*P*F = 1 from Lower.Duality.Low.average_sign hi, mul_one]
      _ = A*P + F*(A*P)*F := by
        rw [mul_add]
        congr 1
        simpa only [mul_assoc] using congrArg (fun C => C*P*F) hFA.eq.symm
  have hP : representBit β s P = plusDigit β i := by
    change representBit β s (Light.Edge.average hi) = _
    rw [Lower.Duality.Low.average_region, representBit_region, plusDigit]
  have hF : representBit β s F = signDigit β i := by
    change representBit β s (Lower.Duality.Low.sign hi) = _
    rw [Lower.Duality.Low.sign, representBit_region, signDigit]
  have hT : representBit β s T = digit β s M := by
    dsimp only [representBit, T]
    rw [StarAlgEquiv.symm_apply_apply]
  refine ⟨N, hN, ?_⟩
  simpa only [A, representBit_region, representBit_add, representBit_mul, hP, hF, hT] using
    congrArg (representBit β s) h

private theorem contract_apply {A : Whole β →L[ℂ] Whole β} (hA : ‖A‖ ≤ 1) (x : Whole β) :
    ‖A x‖ ≤ ‖x‖ :=
  (A.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

theorem low (Y : Whole β →L[ℂ] Whole β) (K : ℝ)
    (happrox : ∀ x : Finset (Whole β), ∀ ε : ℝ, 0 < ε →
      ∃ (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ),
        ‖M‖ ≤ K ∧ ∀ z ∈ x, ‖digit β s M z - Y z‖ ≤ ε)
    (S : Finset Bit)
    (hcomm : ∀ s : Finset Bit, s ⊆ S → ∀ M : Matrix (Row s) (Row s) ℂ, Commute (digit β s M) Y)
    (x : Finset (Whole β)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ),
      Disjoint s S ∧ ‖M‖ ≤ K ∧ ∀ z ∈ x, ‖digit β s M z - Y z‖ ≤ ε := by
  classical
  revert hcomm x ε
  refine Finset.induction_on S ?_ ?_
  · intro _ x ε hε
    obtain ⟨s, M, hM, he⟩ := happrox x ε hε
    exact ⟨s, M, Finset.disjoint_empty_right s, hM, he⟩
  · intro i S hi ih hcomm x ε hε
    let P := plusDigit β i
    let F := signDigit β i
    obtain ⟨hPnorm, hFnorm, hPP, hPF⟩ := bit_relations β i
    let test := x ∪ (x.image P ∪ x.image (fun z => P (F z)))
    have him : {i} ⊆ insert i S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have hPY : Commute P Y := hcomm {i} him (Lower.Duality.Low.averageMatrix i)
    have hFY : Commute F Y := hcomm {i} him (Lower.Duality.Low.signMatrix i)
    obtain ⟨s, M, hs, hM, he⟩ := ih
      (fun t ht => hcomm t (ht.trans (Finset.subset_insert _ _))) test (half_pos hε)
    by_cases his : i ∈ s
    · obtain ⟨N, hN, hDN⟩ := erase_digit β his M
      have hY : Y = P*Y*P + F*(P*Y*P)*F := by
        change P*P = P at hPP
        have hPY' : P*Y*P = P*Y := by
          rw [mul_assoc, ← hPY.eq, ← mul_assoc, hPP]
        have hFY' : F*(P*Y)*F = (F*P*F)*Y := by
          calc
            _ = (F*P)*(Y*F) := by noncomm_ring
            _ = _ := by
              rw [← hFY.eq]
              simp only [mul_assoc]
        rw [hPY', hFY']
        change Y = P.comp Y + (F*P*F).comp Y
        rw [← ContinuousLinearMap.add_comp, show P + F*P*F = 1 from hPF]
        exact (one_mul Y).symm
      refine ⟨s.erase i, N, ?_, hN.trans hM, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro j hj hjs
        obtain ⟨hji, hjs'⟩ := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp hjs).elim hji (Finset.disjoint_left.mp hs hjs')
      · intro z hz
        have hzP : P z ∈ test := Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem P hz))
        have hzF : P (F z) ∈ test := Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun z => P (F z)) hz))
        have h₁ := (contract_apply β hPnorm (digit β s M (P z) - Y (P z))).trans (he _ hzP)
        have h₂ := (contract_apply β hFnorm (P (digit β s M (P (F z)) - Y (P (F z))))).trans
          ((contract_apply β hPnorm _).trans (he _ hzF))
        change digit β (s.erase i) N = P*digit β s M*P + F*(P*digit β s M*P)*F at hDN
        have hEq : digit β (s.erase i) N z - Y z =
            P (digit β s M (P z) - Y (P z)) + F (P (digit β s M (P (F z)) - Y (P (F z)))) := by
          have hNz := congrArg (fun A : Whole β →L[ℂ] Whole β => A z) hDN
          have hYz := congrArg (fun A : Whole β →L[ℂ] Whole β => A z) hY
          simp only [add_apply, mul_apply_eq_comp] at hNz hYz
          rw [hNz, hYz, add_sub_add_comm]
          simp only [map_sub]
        rw [hEq]
        exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (add_halves ε)
    · refine ⟨s, M, ?_, hM, fun z hz => (he z (Finset.mem_union_left _ hz)).trans ?_⟩
      · apply Finset.disjoint_left.mpr
        intro j hj hjs
        exact (Finset.mem_insert.mp hjs).elim (fun h => his (h ▸ hj)) (Finset.disjoint_left.mp hs hj)
      · exact half_le_self hε.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
