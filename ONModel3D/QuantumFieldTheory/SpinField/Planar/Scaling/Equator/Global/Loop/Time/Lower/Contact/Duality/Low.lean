module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Low.Sign
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Compress
import Mathlib.Tactic.NoncommRing

/-! Remove any finite set of digits that commutes with the target operator. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open MeasureTheory StatisticalMechanics Matrix UniqueCFT.Entropy
open Light Edge
open Light.Plane (Whole)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open NonGaussian (betaChi)
open scoped Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

private def represented (s : Finset Bit)
    (T : EuclideanSpace ℂ (Row s) →L[ℂ] EuclideanSpace ℂ (Row s)) : Whole ν →L[ℂ] Whole ν :=
  digit hν s ((Matrix.toEuclideanCLM (n := Row s) (𝕜 := ℂ)).symm T)

private theorem represented_mul {s : Finset Bit}
    (A B : EuclideanSpace ℂ (Row s) →L[ℂ] EuclideanSpace ℂ (Row s)) :
    represented hν s (A*B) = represented hν s A * represented hν s B := by
  rw [represented, map_mul, digit_mul, represented, represented]

private theorem represented_add {s : Finset Bit}
    (A B : EuclideanSpace ℂ (Row s) →L[ℂ] EuclideanSpace ℂ (Row s)) :
    represented hν s (A+B) = represented hν s A + represented hν s B := by
  rw [represented, map_add, digit_add, represented, represented]

private theorem represented_one (s : Finset Bit) : represented hν s 1 = 1 := by
  rw [represented, map_one, digit_one]

private theorem represented_norm {s : Finset Bit}
    (A : EuclideanSpace ℂ (Row s) →L[ℂ] EuclideanSpace ℂ (Row s)) :
    ‖represented hν s A‖ ≤ ‖A‖ := by
  refine (digit_bound hν s _).trans_eq ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]

private theorem represented_region {s t : Finset Bit} (h : s ⊆ t) (M : Matrix (Row s) (Row s) ℂ) :
    represented hν t (Wave.onRegion h M) = digit hν s M :=
  digit_extend hν h M

private def plusDigit (i : Bit) : Whole ν →L[ℂ] Whole ν :=
  digit hν {i} (Low.averageMatrix i)

private def signDigit (i : Bit) : Whole ν →L[ℂ] Whole ν :=
  digit hν {i} (Low.signMatrix i)

private theorem bit_relations (i : Bit) :
    ‖plusDigit hν i‖ ≤ 1 ∧ ‖signDigit hν i‖ ≤ 1 ∧
      plusDigit hν i * plusDigit hν i = plusDigit hν i ∧
      plusDigit hν i + signDigit hν i * plusDigit hν i * signDigit hν i = 1 := by
  let hi := Finset.mem_singleton_self i
  have hP : represented hν {i} (Edge.average hi) = plusDigit hν i := by
    rw [Low.average_region, represented_region, plusDigit]
  have hF : represented hν {i} (Low.sign hi) = signDigit hν i := by
    rw [Low.sign, represented_region, signDigit]
  refine ⟨(hP ▸ represented_norm hν (Edge.average hi)).trans (average_norm hi),
    (hF ▸ represented_norm hν (Low.sign hi)).trans (Low.sign_norm hi), ?_, ?_⟩
  · simpa only [represented_mul, hP] using congrArg (represented hν {i}) (average_mul_self hi)
  · simpa only [represented_add, represented_mul, represented_one, hP, hF] using
      congrArg (represented hν {i}) (Low.average_sign hi)

private theorem erase_digit {s : Finset Bit} {i : Bit} (hi : i ∈ s)
    (M : Matrix (Row s) (Row s) ℂ) :
    ∃ N : Matrix (Row (s.erase i)) (Row (s.erase i)) ℂ, ‖N‖ ≤ ‖M‖ ∧
      digit hν (s.erase i) N =
        plusDigit hν i * digit hν s M * plusDigit hν i +
          signDigit hν i * (plusDigit hν i * digit hν s M * plusDigit hν i) * signDigit hν i := by
  obtain ⟨N, hN, hPN⟩ := average_local hi M
  let A := Wave.onRegion (Finset.erase_subset i s) N
  let P := Edge.average hi
  let F := Low.sign hi
  let T := Matrix.toEuclideanCLM (n := Row s) (𝕜 := ℂ) M
  have hFA : Commute F A :=
    Wave.disjoint_commute (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i s))
      (Finset.singleton_subset_iff.mpr hi) (Finset.erase_subset i s) _ _
  have h : A = P*T*P + F*(P*T*P)*F := by
    change P*T*P = A*P at hPN
    rw [hPN]
    calc
      A = A*(P + F*P*F) := by rw [show P + F*P*F = 1 from Low.average_sign hi, mul_one]
      _ = A*P + F*(A*P)*F := by
        rw [mul_add]
        congr 1
        simpa only [mul_assoc] using congrArg (fun C => C*P*F) hFA.eq.symm
  have hP : represented hν s P = plusDigit hν i := by
    change represented hν s (Edge.average hi) = _
    rw [Low.average_region, represented_region, plusDigit]
  have hF : represented hν s F = signDigit hν i := by
    change represented hν s (Low.sign hi) = _
    rw [Low.sign, represented_region, signDigit]
  have hT : represented hν s T = digit hν s M := by
    dsimp only [represented, T]
    rw [StarAlgEquiv.symm_apply_apply]
  refine ⟨N, hN, ?_⟩
  simpa only [A, represented_region, represented_add, represented_mul, hP, hF, hT] using
    congrArg (represented hν s) h

private theorem contract_apply {A : Whole ν →L[ℂ] Whole ν} (hA : ‖A‖ ≤ 1) (x : Whole ν) :
    ‖A x‖ ≤ ‖x‖ :=
  (A.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

theorem low (Y : Whole ν →L[ℂ] Whole ν) (K : ℝ)
    (happrox : ∀ x : Finset (Whole ν), ∀ ε : ℝ, 0 < ε →
      ∃ (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ),
        ‖M‖ ≤ K ∧ ∀ z ∈ x, ‖digit hν s M z - Y z‖ ≤ ε)
    (S : Finset Bit)
    (hcomm : ∀ s : Finset Bit, s ⊆ S → ∀ M : Matrix (Row s) (Row s) ℂ, Commute (digit hν s M) Y)
    (x : Finset (Whole ν)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ),
      Disjoint s S ∧ ‖M‖ ≤ K ∧ ∀ z ∈ x, ‖digit hν s M z - Y z‖ ≤ ε := by
  classical
  revert hcomm x ε
  refine Finset.induction_on S ?_ ?_
  · intro _ x ε hε
    obtain ⟨s, M, hM, he⟩ := happrox x ε hε
    exact ⟨s, M, Finset.disjoint_empty_right s, hM, he⟩
  · intro i S hi ih hcomm x ε hε
    let P := plusDigit hν i
    let F := signDigit hν i
    obtain ⟨hPnorm, hFnorm, hPP, hPF⟩ := bit_relations hν i
    let test := x ∪ (x.image P ∪ x.image (fun z => P (F z)))
    have him : {i} ⊆ insert i S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have hPY : Commute P Y := hcomm {i} him (Low.averageMatrix i)
    have hFY : Commute F Y := hcomm {i} him (Low.signMatrix i)
    obtain ⟨s, M, hs, hM, he⟩ := ih
      (fun t ht => hcomm t (ht.trans (Finset.subset_insert _ _))) test (half_pos hε)
    by_cases his : i ∈ s
    · obtain ⟨N, hN, hDN⟩ := erase_digit hν his M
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
        have h₁ := (contract_apply hPnorm (digit hν s M (P z) - Y (P z))).trans (he _ hzP)
        have h₂ := (contract_apply hFnorm (P (digit hν s M (P (F z)) - Y (P (F z))))).trans
          ((contract_apply hPnorm _).trans (he _ hzF))
        change digit hν (s.erase i) N = P*digit hν s M*P + F*(P*digit hν s M*P)*F at hDN
        have hEq : digit hν (s.erase i) N z - Y z =
            P (digit hν s M (P z) - Y (P z)) + F (P (digit hν s M (P (F z)) - Y (P (F z)))) := by
          have hNz := congrArg (fun A : Whole ν →L[ℂ] Whole ν => A z) hDN
          have hYz := congrArg (fun A : Whole ν →L[ℂ] Whole ν => A z) hY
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
