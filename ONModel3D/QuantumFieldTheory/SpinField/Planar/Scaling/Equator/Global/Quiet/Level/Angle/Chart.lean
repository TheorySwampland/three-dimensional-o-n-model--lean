module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Geometry
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-! In the plane chart the second spatial axis is the first axis of the
Wightman coordinates. A translated Euclidean slab becomes a mark with
independent space and time scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set
open Critical.Rotation (Plane)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Margin Rigid.Special.Axis.Probe
open Rigid.Special.Axis.MagneticNet (independentSlab)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology

def swapPoint : Point 2 ≃L[ℝ] Point 2 :=
  Reading.event.trans (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    Transfer.swap.toContinuousLinearEquiv).trans Reading.event.symm)

theorem event_swapPoint (x : Point 2) :
    Reading.event (swapPoint x) = (x 0,Transfer.swap (Reading.event x).2) :=
  Reading.event.apply_symm_apply _

theorem swapPoint_zero (x : Point 2) : swapPoint x 0 = x 0 := congrArg Prod.fst (event_swapPoint x)

theorem swapPoint_one (x : Point 2) : swapPoint x 1 = x 2 := by
  have h := congrArg (fun z => z.2 0) (event_swapPoint x)
  exact h.trans (Transfer.swap_zero _)

theorem swapPoint_two (x : Point 2) : swapPoint x 2 = x 1 := by
  have h := congrArg (fun z => z.2 1) (event_swapPoint x)
  exact h.trans (Transfer.swap_one _)

theorem swapPoint_swapPoint (x : Point 2) : swapPoint (swapPoint x) = x := by
  apply Reading.event.injective
  rw [event_swapPoint,event_swapPoint,swapPoint_zero]
  exact Prod.ext rfl (Transfer.swap_swap _)

theorem swapPoint_time (s : ℝ) : swapPoint (Pi.single 0 s) = timeShiftVec 2 s := by
  ext i
  fin_cases i <;> simp [swapPoint_zero,swapPoint_one,swapPoint_two,timeShiftVec]

def swapTest : RealTest →L[ℝ] RealTest := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ swapPoint

theorem swapTest_apply (f : RealTest) (x : Point 2) : swapTest f x = f (swapPoint x) := rfl

theorem swapTest_support (f : RealTest) : tsupport ⇑(swapTest f) = swapPoint ⁻¹' tsupport ⇑f :=
  tsupport_comp_eq_preimage ⇑f swapPoint.toHomeomorph

theorem swapTest_compact {f : RealTest} (h : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(swapTest f) := h.comp_homeomorph swapPoint.toHomeomorph

theorem swapTest_swapTest (f : RealTest) : swapTest (swapTest f) = f := by
  apply SchwartzMap.ext
  intro x
  rw [swapTest_apply,swapTest_apply,swapPoint_swapPoint]

theorem swapTest_shift (i : Fin 2) (f : RealTest) (s : ℝ) (w : Field 2) :
    w (componentTest i (swapTest (UniqueCFT.GNS.shift (timeShiftVec 2 s) f))) =
      Selection.Letter.Packet.Field.Annulus.move (Pi.single 0 s) w (componentTest i (swapTest f)) := by
  rw [← placed_apply]
  refine congrArg (fun g => w (componentTest i g)) (SchwartzMap.ext fun x => ?_)
  rw [placed,SchwartzMap.compSubConstCLM_apply,swapTest_apply,swapTest_apply,map_sub,swapPoint_time]
  rfl

theorem HeatGap.Inside.swap {s : ℝ} {g : HeatGap s} {f : RealTest} (h : g.Inside f) :
    g.Inside (swapTest f) := by
  intro x hx
  rw [swapTest_support] at hx
  simpa only [swapPoint_zero] using h (swapPoint x) hx

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

/-- One trace from the family of spatial windows. -/
def traceMark (T : Traces hm) (i : Fin 2) (k : ℕ) (y : Plane) : Mark hm :=
  Mark.ofSlice T (Letter.asWindow ⟨i,k,0,y⟩)

/-- The same trace with a slab at time a. -/
def Mark.atTime (b : Mark hm) (n : ℕ) (a : ℝ) : Mark hm :=
  b.retime (Letter.temporal_smooth ⟨b.color,n,a,0⟩) (Letter.temporal_compact ⟨b.color,n,a,0⟩)

theorem Mark.atTime_temporal (b : Mark hm) (n : ℕ) (a t : ℝ) :
    (b.atTime n a).temporal t = slabTime n (t-a) := rfl

theorem Mark.atTime_plate (b : Mark hm) (n : ℕ) (a : ℝ) :
    (b.atTime n a).plate = b.plate := rfl

theorem traceMark_slab (T : Traces hm) (i : Fin 2) (n k : ℕ) (a : ℝ) (y : Plane) :
    swapTest (independentSlab n k a y) = ((traceMark T i k y).atTime n a).test := by
  apply SchwartzMap.ext
  intro x
  have h := PlaneWord.placed_slab_apply (Transfer.chartSmooth k y) (Transfer.chartCompact k y)
    n (x 0) a (Transfer.swap (Reading.event x).2)
  rw [← event_swapPoint,Reading.event.symm_apply_apply] at h
  refine h.trans ?_
  rw [Transfer.chartBump,Function.comp_apply,Transfer.swap_swap,Mark.test,Transfer.separatedTest_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
