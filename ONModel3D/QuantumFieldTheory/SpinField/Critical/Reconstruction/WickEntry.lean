module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition
import OSReconstruction.Adapter.Wightman
import OSReconstruction.Wightman.Reconstruction.WickRotation.WickRotationPairUniqueness

/-! Wick uniqueness is an entrywise statement. The scalar tube identity
requires no positivity across distinct entries. Apply it after extending
a single entry by zero in every other arity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction

variable {n : ℕ} {u : ZeroTest 2 n → ℂ} {w v : Test 2 n → ℂ}

/-- The portion of the pairing needed for uniqueness at a single word. -/
def WickEntry (u : ZeroTest 2 n → ℂ) (w : Test 2 n → ℂ) : Prop :=
  ∃ F : ComplexConfig 2 n → ℂ, DifferentiableOn ℂ F (forwardTube 2 n) ∧
    HasBoundaryValue F w ∧
    ∀ f : ZeroTest 2 n, u f = ∫ x : Config 2 n, F (wickRotate x) * f.val x

theorem WickEntry.zero (n : ℕ) : WickEntry (n := n) 0 0 := by
  refine ⟨fun _ => 0,differentiableOn_const _,?_,?_⟩
  · intro f η _
    simp only [zero_mul,integral_zero,Pi.zero_apply]
    exact tendsto_const_nhds
  · intro f
    simp only [zero_mul,integral_zero,Pi.zero_apply]

theorem WickEntry.isolate (h : WickEntry u w) :
    IsWickPair (Function.update (0 : SchwingerFamily 2) n u)
      (Function.update (0 : NPointFamily 2) n w) := by
  intro m
  by_cases he : m = n
  · subst m
    simp only [Function.update_self]
    exact h
  · simp only [Function.update_of_ne he,Pi.zero_apply]
    exact WickEntry.zero m

theorem WickEntry.unique (hw : WickEntry u w) (hv : WickEntry u v) : w = v := by
  have he := OSReconstruction.wickRotationPair_unique ((pair_iff _ _).mp hw.isolate)
    ((pair_iff _ _).mp hv.isolate)
  simpa only [Function.update_self] using congrFun he n

variable {N : ℕ+} {S : MomentFamily N} {W V : JointDistribution 2 (Fin N)}

theorem wickEntry (h : IsJointWickPair S W) (n : ℕ) (l : Fin n → Fin N) :
    WickEntry (fun f : ZeroTest 2 n => S n l f.val) (W n l) := by
  obtain ⟨F,hF,_,hb,he⟩ := h n l
  exact ⟨F,hF,hb,fun f => (he f).2⟩

theorem joint_wick_unique (hw : IsJointWickPair S W) (hv : IsJointWickPair S V) :
    W = V := by
  funext n l
  exact ContinuousLinearMap.ext fun f => congrFun ((wickEntry hw n l).unique (wickEntry hv n l)) f

theorem zero_of_euclidean_zero (hw : IsJointWickPair S W) {l : Fin n → Fin N}
    (hz : ∀ f : ZeroTest 2 n, S n l f.val = 0) : W n l = 0 := by
  have he := wickEntry hw n l
  rw [show (fun f : ZeroTest 2 n => S n l f.val) = 0 from funext hz] at he
  exact ContinuousLinearMap.ext fun f => congrFun (he.unique (WickEntry.zero n)) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
