module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space.Matrix

/-! Conformality gives invariance under the whole signed spatial
group, including reflections. At coincident sites both readings
vanish by the definition of the real law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Mark
open QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open Letter.Period.Magnetic.Short (locations units)
open Recovery.Letter.Restart.Symmetry (point_linear point_linear_apply matrix matrix_point matrix_orthogonal)
open Network.Flow.Grade (law law_entry)
open scoped Classical

variable (s : Spatial) {K : Kernel 2} {δ : ℝ}

theorem places (w : Family) : locations (family (s,1) w) =
    point_linear s ∘ locations w := funext fun i => center_item (s,1) (w.2 i)

theorem spatial_word (w : Family) :
    spatial s (word ℝ w) = word ℝ (family (s,1) w) := by
  rw [word,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [spatial_token]
  change token ℝ _ = token ℝ (item (s,1) (w.2 i)).pin
  cases w.2 i <;> rfl

variable (hK : (magneticExtension K).IsConformal fun _ => δ)
include hK

theorem scalar {n : ℕ} (c : Fin n → Fin 2) {x : Config 2 n}
    (hx : Function.Injective x) :
    K n c (point_linear s ∘ x) = K n c x := by
  have h := (hK.primary n (.inl ∘ c) x hx).1 (matrix s) 0 1 (matrix_orthogonal s) one_pos
  have he : ScalarStressKernel.transform (matrix s) ∘ (.inl ∘ c) =
      (.inl ∘ c : Fin n → Fin 2 ⊕ Stress.Tensor) := rfl
  rw [he] at h
  simp only [magneticExtension_spin,Real.one_rpow,one_mul,one_smul,add_zero] at h
  refine Eq.trans ?_ h
  refine congrArg (K n c) (funext fun i => ?_)
  exact (matrix_point s (x i)).symm

theorem moment_turn (w : Family) :
    moment (Network.Flow.Grade.law K δ) (family (s,1) w) = moment (Network.Flow.Grade.law K δ) w := by
  have hu : units (fun x => x^δ) (family (s,1) w) = units (fun x => x^δ) w :=
    Finset.prod_congr rfl fun i _ => congrArg (fun x => x^δ) (first (s,1) (w.2 i))
  have hl : (fun i => ((family (s,1) w).2 i).pin.2.2) = fun i => (w.2 i).pin.2.2 := by
    funext i
    change (item (s,1) (w.2 i)).pin.2.2 = _
    cases w.2 i <;> rfl
  have hi : Function.Injective (locations (family (s,1) w)) ↔ Function.Injective (locations w) := by
    rw [places]
    exact ⟨fun h _ _ he => h (congrArg (point_linear s) he),
      fun h => (point_linear s).injective.comp h⟩
  rw [law_entry hK,law_entry hK]
  by_cases h : Function.Injective (locations w)
  · rw [ite_eq_left h,ite_eq_left (hi.mpr h),hu,hl,places]
    exact congrArg (_ * ·) (scalar s hK (fun i => (w.2 i).pin.2.2) h)
  rw [ite_eq_right h,ite_eq_right (mt hi.mp h)]

theorem law_turn (z : Space ℝ) : Network.Flow.Grade.law K δ (spatial s z) = Network.Flow.Grade.law K δ z := by
  induction z using AddMonoidAlgebra.induction_on with
  | of m =>
    have ht : word ℝ (Source.list id m) = AddMonoidAlgebra.single m (1:ℝ) := by
      rw [Source.list_word,Speed.Depth.Radial.Magnetic.Word.Cut.Free.product,Multiset.map_id]
    change Network.Flow.Grade.law K δ (spatial s (AddMonoidAlgebra.single m 1)) = Network.Flow.Grade.law K δ (AddMonoidAlgebra.single m 1)
    rw [← ht,spatial_word]
    exact moment_turn s hK _
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul _ _ hy => rw [map_smul,map_smul,map_smul,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
