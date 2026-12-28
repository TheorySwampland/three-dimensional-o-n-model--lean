module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Critical
import Mathlib.Tactic.Positivity

/-! Local point prediction for matched Gaussian reports on the original lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (betaChi boxSum)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord)
open NonGaussian.Threshold (boxSum_pos)
open Thermal.Dose (OneArm)
open Thermal.Reheat (Growth)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {η c B : ℝ}

/-- Matched single-site prediction on a finite free graph. All exact
pins may depend on the chosen geometry and their observed values are
arbitrary. The precision is charged per site across the whole table. -/
theorem matched (hμ : IsFreeBoundaryState betaChi μ) (ha : OneArm μ)
    (hη : 0 < η) (hc : 0 < c) (hg : Growth η c B) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧
      ∀ {ι : Type} [Fintype ι] {Λ : Finset Site} {β : ℝ}
        (hβ : β ∈ Set.Icc 0 betaChi) (A : Bridge.Channel ↥Λ ι) (D : Finset ↥Λ)
        (ξ : Pattern 2 Λ) {x : ↥Λ} {R : ℕ},
        move x.val (box (R+1)) ⊆ Λ →
        (∀ y ∈ D, y.val ∉ move x.val (box R)) →
        (∀ k, 0 ≤ A.amp k) →
        (∀ i : ↥Λ, (∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2) *
          boxSum μ R ≤ ε) →
        ∀ i : Fin 2, moment (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure
          (A.input D ξ) (fun σ => coord i x (splice D σ ξ)) 16 ≤
          M * (boxSum μ R / ((R:ℝ)+1)^3)^8 := by
  obtain ⟨D,C,ν,hD,h,hA⟩ := exists_profile hμ ha hη hc hg
  have hd := zero_lt_one.trans_le hD
  have hC := zero_lt_one.trans_le h.one
  refine ⟨Profile.tolerance C ν / D^2, (4*C*D)^16,
    div_pos h.tolerance_pos (sq_pos_of_pos hd),by positivity, ?_⟩
  intro I hI Λ β hβ A S ξ x R hn hs hu hv i
  have ht (a : ↥Λ) : (∑ k ∈ univ.filter (fun k => A.atSite k = a), A.amp k ^ 2) ≤
      Profile.precision (fun t => D * magnetic μ t) C ν R := by
    rw [Profile.precision, volume hμ, ← div_div]
    exact (le_div_iff₀ (boxSum_pos hμ R)).mpr (hv a)
  refine (single hβ h hA A S ξ hn hs hu ht i).trans_eq ?_
  rw [← magnetic_sq hμ,← pow_mul,← mul_assoc, mul_pow (4*C*D)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
