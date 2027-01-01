module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Tests
import Mathlib.Tactic.Linarith

/-! Use the same interval argument for the measured latitude and both small-circle leaves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

variable {F E : Set ℂ} {e : Bool} {f g : Frame}

open Loop.Ratio (radius)
variable {I : Set ℂ}

open Bow (upper lower)

def Opened (θ d s u r w : ℝ) :=
  IsOpen (Bow.join (θ,r) d (s-u) (s+u)) ∧ IsOpen (upper (θ,r) d (s-u) (s+u)) ∧
    Support w (Bow.join (θ,r) d (s-u) (s+u)) (upper (θ,r) d (s-u) (s+u)) ∧
    upper (θ,r) d (s-u) (s+u) ⊆ Physical.hull (radius (θ,r))

def Closed (θ d s u r w : ℝ) :=
  IsOpen (lower (θ,r) d (s-u) (s+u)) ∧ IsOpen (Bow.cap (θ,r) d (s-u) ∩ Bow.cap (θ,r) d (s+u)) ∧
    Support w (lower (θ,r) d (s-u) (s+u)) (Bow.cap (θ,r) d (s-u) ∩ Bow.cap (θ,r) d (s+u)) ∧
    Bow.cap (θ,r) d (s-u) ∩ Bow.cap (θ,r) d (s+u) ⊆ Physical.hull (radius (θ,r))

theorem outer (ht : θ ∈ belt) (hw : w ∈ tiny) (hu : u ∈ Icc 0 w)
    (hd : 0 ≤ sin d) (hv : Visible d) (ho : ∀ r ∈ widths, Opened θ d s u r w) :
    Plan θ w (fun r => Bow.join (θ,r) d (s-u) (s+u))
      (fun r => upper (θ,r) d (s-u) (s+u)) := by
  have hh : s-u ≤ s+u := by linarith only [hu.1]
  refine plan (e := true) (s := s) (Span.same ((abs_of_nonneg hu.1).trans_le hu.2) d) hv ?_
  intro r hr
  obtain ⟨hi,hj,hk,hb⟩ := ho r hr
  refine ⟨hw,hr,hv,hi,hj,hk,?_,hb,join ht hr d s u w,(sweep ht hr hw hd hu s).1⟩
  rintro z (hz|hz)
  · exact ⟨s-u,left_mem_Icc.mpr hh,hz⟩
  exact ⟨s+u,right_mem_Icc.mpr hh,hz⟩

theorem inner (ht : θ ∈ belt) (hw : w ∈ tiny) (hu : u ∈ Icc 0 w)
    (hd : 0 ≤ sin d) (hv : Visible d) (ho : ∀ r ∈ widths, Closed θ d s u r w) :
    Plan θ w (fun r => lower (θ,r) d (s-u) (s+u))
      (fun r => Bow.cap (θ,r) d (s-u) ∩ Bow.cap (θ,r) d (s+u)) := by
  have hh : s-u ≤ s+u := by linarith only [hu.1]
  refine plan (e := false) (s := s) (Span.same ((abs_of_nonneg hu.1).trans_le hu.2) d) hv ?_
  intro r hr
  obtain ⟨hi,hj,hk,hb⟩ := ho r hr
  refine ⟨hw,hr,hv,hi,hj,hk,?_,hb,(sweep ht hr hw hd hu s).2,meet ht hr d s u w⟩
  intro z hz
  exact ⟨hz _ (left_mem_Icc.mpr hh),hz _ (right_mem_Icc.mpr hh)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
