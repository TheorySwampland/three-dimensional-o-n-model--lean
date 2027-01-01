module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Represent

/-! Every finite set of values in a transported compact test record can be evaluated on a single field in the original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Finset
variable {Φ : Point 2 → Point 2} {w : Point 2 → ℝ} {g : Index → SpinTest 2}

structure Pullback (Φ : Point 2 → Point 2) (w : Point 2 → ℝ) (g : Index → SpinTest 2) : Prop where
  value : ∀ x ∈ core (1/2), ∀ i, g i (Φ x) = w x • i.val x
  supported : ∀ i x, g i x ≠ 0 → ∃ y ∈ core (1/2), Φ y = x

def atPoint (x : Point 2) : SpinTest 2 →ₗ[ℝ] SpinSpace 2 where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Pullback.relations [Fintype I] (h : Pullback Φ w g) (f : I → Index) (c : I → ℝ)
    (hc : ∑ i, c i • (f i).val = 0) : ∑ i, c i • g (f i) = 0 := by
  refine SchwartzMap.ext fun x => ?_
  change atPoint x (∑ i, c i • g (f i)) = atPoint x 0
  rw [map_sum,map_zero]
  by_cases he : ∃ i, g (f i) x ≠ 0
  · obtain ⟨i,hi⟩ := he
    obtain ⟨y,hy,rfl⟩ := h.supported _ _ hi
    have ht := congrArg (atPoint y) hc
    rw [map_sum,map_zero] at ht
    refine Eq.trans ?_ (show w y • (∑ i, atPoint y (c i • (f i).val)) = 0 by rw [ht,smul_zero])
    rw [smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul]
    change c j • g (f j) (Φ y) = w y • c j • (f j).val y
    rw [h.value _ hy,smul_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [map_smul]
  exact smul_eq_zero_of_right _ (not_not.mp (fun h' => he ⟨i,h'⟩))

theorem Pullback.realize (h : Pullback Φ w g) (L : Finset Index) (ω : Field 2) :
    ∃ η : Field 2, ∀ i ∈ L, η i.val = ω (g i) := by
  obtain ⟨η,hη⟩ := represent (f := fun i : ↥L => i.val.val) (g := fun i => g i.val)
    (h.relations Subtype.val) ω
  exact ⟨η,fun i hi => hη ⟨i,hi⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
