module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Radius

/-! Initial norms at the radius of the observed column, from the warm pair estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V} {τ : ℝ}

namespace Column

variable (B : Column S V)

theorem start_sq (w : Cell J K V → ℝ) (ξ : Record K) :
    ‖B.path w 0 ξ‖ ^ 2 ≤
      Schatten.norm 4 (Schatten.frozen Report.final w Report.table (fun k => T.pairTable B.Q k ξ) 0) := by
  have h₁ : Schatten.frozen Report.final w Report.table (fun k => T.pairTable B.Q k ξ) 0 =
      groupMatrix w Report.table (T.pairTable B.Q 0 ξ) := by
    ext a b
    simp only [Schatten.frozen,groupMatrix,Matrix.of_apply,Nat.zero_min]
  rw [h₁,EuclideanSpace.norm_sq_eq]
  simp only [path,Report.vector,read,Nat.zero_min,Real.norm_eq_abs,sq_abs]
  exact Slice.read_le _ _ B.hQ B.hF B.bounded (S.start ξ) (by norm_num : (1:ℝ) ≤ 4)
    (by rw [Schatten.Below,sub_self]; exact Matrix.PosSemidef.zero)

theorem start_le (Λ : Scale V) {u : ℝ} (hu : 0 < u) (hv : Λ.v ≤ u)
    (I : Option (Set V)) (ξ : Record K) :
    ‖B.path (weight B.site m J (atRadius Λ hu) I) 0 ξ‖ ≤
      Schatten.norm 4 (Schatten.frozen Report.final (weight B.site m J Λ I)
        Report.table (fun k => T.pairTable B.Q k ξ) 0) ^ (1/2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (B.start_sq _ ξ))
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun a _ => ?_
  simp only [path,Report.vector,Real.norm_eq_abs,sq_abs,radius_weight Λ hu]
  rw [mul_assoc,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (factor_le Λ hv a).1 (factor_le Λ hv a).2)

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
