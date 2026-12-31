module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Vacant

/-! Insert inside the nearest cell without losing any old support information. On the clear part of the integral the output has a representative on the enlarged registered support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}

open Stress.Fixed.Construction.Mesh.Root (nearest phase phase_mem mem_cell measurable_nearest embed)
open Support (Fiber Carrier)
open Letter.Period.Magnetic (N)
variable {X Y : Finset Site} {r u U T : ℝ} {η θ : Wide}

structure Placement (F : Frame κ) (u r U T b : ℝ) : Prop where
  fit : Fit F
  templates : Slot.Placement F U
  lower : 1/3 ≤ U
  upper : U < 1/2
  spacing : 0 < r
  cap_pos : 0 < b
  cap_le : b ≤ 2
  fraction : 1 ≤ T
  room : r/2 + b*U ≤ u

def clip (F : Frame κ) (u r : ℝ) (X : Finset Site) (w : Flow.Family) : Fiber F u r X :=
  if h : Carrier F u r X w then ⟨w,h⟩ else Support.unit F u r X

theorem measurable_clip (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    Measurable (clip F u r X) :=
  Measurable.dite (f := fun x : ↥{w : Flow.Family | Carrier F u r X w} =>
    (⟨x.val,x.property⟩ : Fiber F u r X)) measurable_id (measurable_const (a := Support.unit F u r X))
    (Support.measurable_carrier F u r X)

def output (i : Fin F.ends.count) (T b : ℝ) (n : ℕ) (w : Fiber F u r X) (z : Space) :
    Site × Fiber F u r X :=
  (site r z,clip F u r X (added F i T b n w.val z))

theorem output_measurable (i : Fin F.ends.count) (T b : ℝ) (n : ℕ) :
    Measurable fun p : Fiber F u r X × Space => output i T b n p.1 p.2 :=
  ((site_measurable _).comp measurable_snd).prodMk ((measurable_clip ..).comp
    ((added_measurable F i T b n).comp
      ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)))

theorem Placement.support (p : Placement F u r U T b)
    {w : Fiber F u r X} (hy : Y ⊆ X) (hw : Carrier F u r Y w.val)
    {z : Space} (hz : z ∈ region r X) (hc : (w.val,z) ∈ vacant F T b)
    (i : Fin F.ends.count) (n : ℕ) :
    (output i T b n w z).2.val = added F i T b n w.val z ∧
      Carrier F u r (insert (site r z) Y) (output i T b n w z).2.val := by
  have hv := (tone_le F p.fraction p.cap_pos w.val z).trans (Local.cap_le ..)
  have he : ‖WithLp.ofLp z - r • embed (site r z)‖ + (tone F T b w.val z).val * U ≤ u :=
    (add_le_add (site_near p.spacing z)
      (mul_le_mul_of_nonneg_right hv (le_trans (by norm_num) p.lower))).trans p.room
  have hh : Carrier F u r (insert (site r z) Y) (added F i T b n w.val z) :=
    supported p.fit p.templates p.upper p.lower hw hc (z := F.octave (cap b w.val z/T)) rfl
      _ he i n
  have hs := hh.enlarge le_rfl (Finset.insert_subset (show site r z ∈ X from hz) hy)
  simp only [output,clip,dite_eq_left hs]
  exact ⟨trivial,hh⟩

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
