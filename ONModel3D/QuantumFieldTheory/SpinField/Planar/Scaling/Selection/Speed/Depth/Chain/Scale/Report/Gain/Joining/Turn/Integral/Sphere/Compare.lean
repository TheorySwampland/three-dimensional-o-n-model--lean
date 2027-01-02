module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere.Read

/-! Compare two shell integrals under a volume-preserving transformation. Identical input words include the empty case without any mass hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere

open Network Network.Flow MeasureTheory
open QFTInfra.Foundation (Point radius)
open Joint.Density (covered cover_form ChargedAt)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {W : Flow.Family → ℝ}
    {o : F.Tables} {P : Type} [MeasurableSpace P] {d : ℕ}
    (E : F.Quantity o (Frame.Place d)) (he : E.weight = F.placed d)
    (σ : P → Flow.Family) (hσ : Measurable σ)
    (Z : Set (P × Point 2)) (hZ : MeasurableSet Z)
    (τ : P → Flow.Family) (hτ : Measurable τ)

local notation "price" => F.diagram.pull τ hτ

variable (σ' : P → Flow.Family) (hσ' : Measurable σ')
    (τ' : P → Flow.Family) (hτ' : Measurable τ')

local notation "charge" => F.diagram.pull τ' hτ'

theorem same (m : ℕ) (a : P) (j : Fin d) (hσ₀ : σ a = σ' a) (hτ₀ : τ a = τ' a) :
    (read E he σ hσ Z hZ τ hτ m).form W (a,j) =
      (read E he σ' hσ' Z hZ τ' hτ' m).form W (a,j) := by
  have hg (y : Point 2) : F.grain m σ Z ((a,j),y) = F.grain m σ' Z ((a,j),y) := by
    by_cases hy : (a,y) ∈ Z
    · simp only [Frame.grain,Set.indicator_of_mem hy,hσ₀]
    simp only [Frame.grain,Set.indicator_of_notMem hy]
  have hf : Fair volume (F.grain m σ Z) (fun _ => 1) F.bound (a,j) ↔
      Fair volume (F.grain m σ' Z) (fun _ => 1) F.bound (a,j) := by simp only [Fair,hg]
  rw [expression,expression]
  refine if_congr hf ?_ rfl
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hc : ChargedAt F m σ price a y ↔ ChargedAt F m σ' charge a y := by
    simp only [ChargedAt,Weight.pull,Function.comp_apply,hσ₀,hτ₀]
  simp only [hg,hc,hσ₀]

theorem compare {a b : P} (j : Fin d) (f : Point 2 → Point 2) (r : ℝ)
    (hm : ∀ g : Point 2 → ℝ, (∫ y, g (f y)) = ∫ y, g y)
    (hw : (σ a).1 ≠ 0) (hv : (σ' b).1 ≠ 0)
    (hr : Room.Region F T F.bound (σ a) (τ a) {y | (a,y) ∈ Z} 1)
    (hr' : Room.Region F T F.bound (σ' b) (τ' b) {y | (b,y) ∈ Z} 1)
    (hz : ∀ y, (a,y) ∈ Z ↔ (b,f y) ∈ Z)
    (hl : ∀ y, (F.around T.fine (σ' b) (f y)).2 = (F.around T.fine (σ a) y).2)
    (hd : ∀ y, (a,y) ∈ Z → E.form W (σ a,F.around T.fine (σ a) y,j) =
      r * E.form W (σ' b,F.around T.fine (σ' b) (f y),j)) :
    (read E he σ hσ Z hZ τ hτ T.fine).form W (a,j) =
      r * (read E he σ' hσ' Z hZ τ' hτ' T.fine).form W (b,j) := by
  rw [actual E he σ hσ Z hZ τ hτ j hw hr,actual E he σ' hσ' Z hZ τ' hτ' j hv hr']
  conv_rhs => rw [← hm,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : (a,y) ∈ Z
  · rw [hd y hy]
    simp only [Frame.grain,Set.indicator_of_mem hy,Set.indicator_of_mem ((hz y).mp hy),hl]
    exact mul_left_comm _ _ _
  simp only [Frame.grain,Set.indicator_of_notMem hy,Set.indicator_of_notMem (mt (hz y).mpr hy),
    zero_mul,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere
end
