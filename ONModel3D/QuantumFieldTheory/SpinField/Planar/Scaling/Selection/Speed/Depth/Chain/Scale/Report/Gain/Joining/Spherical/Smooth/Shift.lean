module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Positive
public import NonzeroQFT.RegularityNativeMirror
public import NonzeroQFT.RegularityMoment
import Mathlib.Tactic.Ring

/-! Move a compact magnetic block into the positive half-space and conjugate the displacement by time reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply shiftProbe shiftProbe_apply)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

def time (t : ℝ) : Point 2 := Pi.single 0 t

def later (t : ℝ) (f : RealTest) := shiftProbe (time t) f

theorem time_add (t s : ℝ) : time (t+s) = time t + time s := by
  simp only [time,Pi.single_add]

theorem time_zero : time 0 = 0 := Pi.single_zero _

theorem time_at (t : ℝ) : time t 0 = t := Pi.single_eq_same _ _

theorem continuous_time : Continuous time := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = 0
  · subst i
    simp only [time_at]
    exact continuous_id
  simp only [time,Pi.single_eq_of_ne hi]
  exact continuous_const

theorem later_add (t s : ℝ) : later t ∘ later s = later (t+s) := by
  funext f
  apply SchwartzMap.ext
  intro x
  simp only [Function.comp_apply,later,shiftProbe_apply,time_add,sub_sub]

theorem later_zero : later 0 = id := by
  funext f
  apply SchwartzMap.ext
  intro x
  simp only [later,shiftProbe_apply,time_zero,sub_zero,id_eq]

theorem later_reflect (t : ℝ) : (later t ∘ mirror) ∘ later t = mirror := by
  funext f
  apply SchwartzMap.ext
  intro x
  change f ((coordinateFieldMirror 0).reflect (x-time t) - time t) =
    f ((coordinateFieldMirror 0).reflect x)
  congr 1
  funext i
  rw [Pi.sub_apply,coordinateFieldMirror_reflect_apply,coordinateFieldMirror_reflect_apply,
    Pi.sub_apply]
  by_cases hi : i = 0
  · subst i
    simp only [ite_true]
    ring
  simp [time,hi]

theorem later_compact {f : RealTest} (hf : HasCompactSupport ⇑f) (t : ℝ) :
    HasCompactSupport ⇑(later t f) :=
  hf.comp_homeomorph (Homeomorph.subRight (time t))

theorem mirror_compact {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(mirror f) :=
  hf.comp_homeomorph (coordinateFieldMirror 0).reflect.toHomeomorph

theorem later_half {f : RealTest} (hf : Half f) {t : ℝ} (ht : 0 ≤ t) :
    Half (later t f) := by
  refine ⟨later_compact hf.1 t, fun x hx => ?_⟩
  have he : tsupport ⇑(later t f) ⊆ (fun y => y - time t) ⁻¹' tsupport ⇑f :=
    closure_minimal (fun _ h => subset_tsupport _ h)
      ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
  have hu := hf.2 (x-time t) (he hx)
  rw [Pi.sub_apply,time_at] at hu
  exact ht.trans_lt (sub_pos.mp hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
