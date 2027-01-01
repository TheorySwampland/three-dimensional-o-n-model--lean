module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Marks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only the sites retained by the outer cutoff need a bound for
the endpoint marks. Divide by the mark budget after this restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

def clip (F : Frame) (w : Window) (J : Site → ℝ) (H : ℝ) (z : Site) :=
  if ‖F.position z‖ ≤ 4*w.L then J z/H else 0

theorem clip_bound (hh : 0 < H)
    (hj : ∀ z, ‖F.position z‖ ≤ 4*w.L → |J z| ≤ H) (z : Site) :
    |clip F w J H z| ≤ 1 := by
  rw [clip]
  split
  next hz =>
    rw [abs_div,abs_of_pos hh,div_le_one hh]
    exact hj z hz
  simp

theorem clip_eq (hw : 0 < w.L) (hh : 0 < H) (i : Fin 3) (e : Endpoint.Mode) :
    Endpoint.read F w a f ω J i e =
      H * Endpoint.read F w a f ω (clip F w J H) i e := by
  rw [Endpoint.read,Endpoint.read,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [clip]
  split
  · field_simp
  next hz => simp only [Source.Insertion.coefficient,cut_zero hw (le_of_not_ge hz),mul_zero,zero_mul]

theorem mode_loss (h : Base F Y w M a q p C l K R)
    (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hl : Length F w ω M p R) (hv : v ∈ Icc w.v w.u)
    (hj : ∀ z, ‖F.position z‖ ≤ 4*w.L → |J z| ≤ R^13)
    (i : Fin 3) (e : Endpoint.Mode) :
    let f := F.source (cut w.f) ω
    |Endpoint.read F (widen w v) a f ω J i e - Endpoint.read F w a f ω J i e| ≤
      R^113*v^(Y.σ/2) := by
  intro f
  have hr := pow_pos (zero_lt_one.trans_le h.large) 13
  have hw := zero_lt_one.trans_le (h.packet.test.trans h.packet.edge)
  have hw' : 0 < (widen w v).L := hw
  rw [clip_eq hw' hr,clip_eq hw hr]
  change |R^13 * Endpoint.read F (widen w v) a f ω (clip F w J (R^13)) i e -
    R^13 * Endpoint.read F w a f ω (clip F w J (R^13)) i e| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left (marked_loss h s d hl hv (clip_bound hr hj) i e)
    hr.le).trans_eq (by ring)

def Bound (F : Frame) (w : Window) (a R : ℝ) (ω : Point 2 → ℝ) :=
  ∀ z, ‖F.position z‖ ≤ 4*w.L →
    |Source.Insertion.drift F.ν (F.t+ω (F.position z))/a| ≤ R^13

theorem mark_bound (hw : 0 < w.L) (h : Bound F w a R ω)
    (hg : Test B x g) (hj : ∀ z, |J z| ≤ 1)
    (e : Bool) (z : Site) (hz : ‖F.position z‖ ≤ 4*w.L) :
    |Inward.mark F a ω g J e z| ≤ R^13 := by
  have hm : |Source.Insertion.drift F.ν (F.t+ω (if e then 0 else F.position z))/a| ≤ R^13 := by
    split
    · have hh := h 0 (by rw [Frame.position_zero,norm_zero]; positivity)
      rwa [Frame.position_zero] at hh
    exact h z hz
  simp only [Inward.mark,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (hj z)).trans
    ((mul_le_of_le_one_right (by positivity) (hg.bounded _)).trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
