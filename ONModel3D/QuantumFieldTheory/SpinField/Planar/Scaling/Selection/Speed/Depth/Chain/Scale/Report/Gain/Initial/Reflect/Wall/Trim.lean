module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update

/-! A positive residual on the exterior wall, with no loss in the true mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open MeasureTheory StatisticalMechanics
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Selection.Network.Eliminate.Wall (Test)

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)
local notation "free" => Recovery.Block.Compact.Cut.law

variable {ν : ProbabilityMeasure Ω} {x y : Site} {r s t : ℕ} {F G : Observable} {K D : ℝ}

/-- Put all the excess above the constant part into a positive
function. This keeps its true mean below the original mean. -/
theorem trim (ht : 0 < t) (hK : 0 ≤ K) (X Y : Test t) (hx : ∀ σ, 0 ≤ X.val σ)
    (hxy : ∀ σ, |X.val σ - Y.val σ| ≤ K) :
    ∃ U : Test t, (∀ σ, 0 ≤ U.val σ) ∧
      (∀ σ, U.val σ ≤ gibbsAverage (box (t-1)) X.val σ) ∧
      (∀ σ, gibbsAverage (box (t-1)) X.val σ ≤ K + U.val σ) ∧
      (∫ σ, U.val σ ∂(freeCube t).toMeasure) ≤ prediction Y.val t := by
  let A := gibbsAverage (box (t-1)) X.val
  let B := gibbsAverage (box (t-1)) Y.val
  let U : Observable := fun σ => max 0 (A σ - K)
  have ha : IsBoundedObservable A := X.property.1.gibbsAverage _
  have hb : IsBoundedObservable B := Y.property.1.gibbsAverage _
  have hd : DependsOn A (box t : Set Site) :=
    (wall_dependsOn ht X.property.1.1 X.property.2).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hu (σ) : 0 ≤ U σ := le_max_left _ _
  have hu' (σ) : U σ ≤ A σ := max_le (integral_nonneg hx) (sub_le_self _ hK)
  have hc : IsBoundedObservable U := by
    obtain ⟨M,hM⟩ := ha.2
    refine ⟨measurable_const.max (ha.1.sub measurable_const),M,fun σ => ?_⟩
    rw [abs_of_nonneg (hu σ)]
    exact (hu' σ).trans ((le_abs_self _).trans (hM σ))
  have hs : DependsOn U (box t : Set Site) := fun _ _ e => congrArg (fun z => max 0 (z-K)) (hd e)
  refine ⟨⟨U,hc,hs⟩,hu,hu',fun σ => ?_,?_⟩
  · exact (sub_le_iff_le_add'.mp (show A σ - K ≤ U σ from le_max_right _ _))
  · rw [prediction_wall Y.property.1.1]
    refine integral_mono (hc.integrable _) (hb.integrable _).abs (fun σ => ?_)
    let μ := updateLaw betaChi (box (t-1)) σ
    have hab : A σ - B σ ≤ K := by
      change (∫ τ, X.val τ ∂μ.toMeasure) - (∫ τ, Y.val τ ∂μ.toMeasure) ≤ K
      rw [← integral_sub (X.property.1.integrable μ) (Y.property.1.integrable μ)]
      exact (integral_mono ((X.property.1.integrable μ).sub (Y.property.1.integrable μ))
        (integrable_const K) (fun τ => (le_abs_self _).trans (hxy τ))).trans_eq (by simp)
    exact max_le (abs_nonneg _) ((sub_le_comm.mp hab).trans (le_abs_self _))

/-- After paying a constant times the original mean, it suffices to
retain a positive local residual with the improved free charge. -/
def Residual (ν : ProbabilityMeasure Ω) (x : Site) (t : ℕ) (F : Observable) (K D : ℝ) : Prop :=
  ∃ U, Local x t U ∧ cost x t U ≤ D ∧ (∫ σ, U σ ∂ν.toMeasure) ≤ (∫ σ, F σ ∂ν.toMeasure) ∧
    ∀ σ, gibbsAverage (StatisticalMechanics.move x (box (t-1))) F σ ≤ K * (∫ τ, F τ ∂ν.toMeasure) + U σ

theorem Split.residual (h : Split ν r t K D) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (ht : r ≤ t) (hK : 0 ≤ K) (hf : Local x r F) :
    Residual ν x t F K (D * cost x r F) := by
  let X : Test r := ⟨F ∘ θ (-x),hf.test⟩
  have hx (σ) : 0 ≤ X.val σ := hf.nonneg _
  obtain ⟨Y,hy,hxy⟩ := h X hx
  have he : (∫ σ, X.val σ ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure :=
    mean_shift hν hf.bounded (-x)
  rw [he] at hxy
  obtain ⟨U,hu,hu',hv,hcost⟩ := trim (hr.trans_le ht)
    (mul_nonneg hK (integral_nonneg hf.nonneg)) (enlarge ht X) Y hx hxy
  have hshift : gibbsAverage (box (t-1)) X.val ∘ θ x =
      gibbsAverage (StatisticalMechanics.move x (box (t-1))) F := by
    rw [gibbsAverage_shift X.property.1.1,show X.val ∘ θ x = F from unshift x F]
  have hb : IsBoundedObservable (U.val ∘ θ x) := U.property.1.translate _
  refine ⟨U.val ∘ θ x,⟨hb,fun σ => hu _,shift_dependsOn U.property.2 x⟩,?_,?_,?_⟩
  · rw [cost_shift U.property.1]
    exact hcost.trans (hy.trans_eq (congrArg (D * ·) (hf.prediction_eq hr)))
  · rw [integral_update_of_gibbs (free_isGibbs hν) (StatisticalMechanics.move x (box (t-1))) (hf.bounded.integrable ν)]
    refine integral_mono (hb.integrable _) ((hf.bounded.gibbsAverage _).integrable ν) fun σ => ?_
    exact (hu' (θ x σ)).trans_eq (congrFun hshift σ)
  · intro σ
    rw [← hshift]
    exact hv _

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
