module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Collect one actual visit, including the sensor estimates at every position used in the spatial sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}
open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (cut dyadicCost dyadicCost_ge)
open Source.Insertion (drift coefficient)
open Source.Distant (proximity proximity_price capacity capacity_pos bulk bulk_pos ball_price exterior_sum)
open scoped Classical
variable {ρ β η γ E P Z : ℝ} {x y : Point 2} {i : Fin 3} {J : Site → ℝ}
    {Y : Site → ℝ} {s : Finset Site}
open Moment.Trial (Budget Length SourceData schedule stage hole source_zero coupled regular)
open Source.Expansion (affine)
variable {j : Site}
variable {R₀ C₀ : ℝ}

structure Entry (F : Frame) (S : Shell F.ν B G) (w : Window)
    (M a q p D l m e K β ρ L : ℝ) (c x : Point 2) (ω g : Point 2 → ℝ) : Prop where
  law : Optics.Constants F.ν K
  room : Chart.plain K+1 ≤ B
  slow : S.σ ≤ 1/8
  packet : Packet F S w M a q p D l
  widths : Widths w G S.μ e m M
  drift : Drift F M a p D
  step : 5 ≤ m
  thin : 12*e ≤ 1
  budget : p ∈ Ioc (0:ℝ) (1/10000)
  rate : β ∈ Ioc (0:ℝ) (1/100)
  absorb : 4*p ≤ β/2
  shape : Shape 1 ρ L c ω
  limits : Range 1 ρ L c x m
  test : Test 1 x g

abbrev value (F : Frame) (w : Window) (ω : Point 2 → ℝ) := F.source (cut w.f) ω

variable (h : Entry F S w M a q p D l m e K β ρ L c x ω g)
include h

theorem Entry.data : SourceData (value F w ω) 0 B (Chart.price K) :=
  Calibration.data h.law h.shape h.limits h.packet.test h.room

theorem Entry.source : PositiveSource (value F w ω) B := source_zero h.data

theorem Entry.weight : 0 < B :=
  (Chart.plain_pos h.law.price.1).trans_le
    ((le_add_of_nonneg_right zero_le_one).trans h.room)

theorem Entry.radius : 0 < w.a := by
  have hp := (exp_pos _).trans_le
    (h.packet.range.trans ((h.packet.aperture.trans h.packet.inner).trans h.packet.outer))
  exact pos_of_mul_pos_right hp S.fraction.1.le

theorem Entry.limit : 0 < w.L := zero_lt_one.trans_le (h.packet.test.trans h.packet.edge)

theorem Entry.length (hb : exp 2 ≤ b) :
    Length F w ω M p (span b ρ p (depth c)) := by
  refine ⟨fun j hj hi => ⟨?_,length_power h.shape h.limits h.budget hb rfl hi⟩⟩
  exact Chart.plate h.packet h.shape h.limits h.widths h.step h.thin hj

theorem Entry.drift_at (j : Site) (hj : ‖F.position j‖ ≤ 4*w.L) (hb : exp 2 ≤ b)
    (hi : ‖F.position j‖ ≤ span b ρ p (depth c)) :
    |Source.Insertion.drift F.ν (F.t+ω (F.position j))/a| ≤ D*(span b ρ p (depth c))^12 := by
  have he := (h.length hb).bounds j hj hi
  have ha := h.packet.slice.size
  have hd := zero_lt_one.trans_le h.packet.budget
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact (h.drift _ he.1).trans ((mul_le_mul_of_nonneg_left he.2
    (by positivity : 0 ≤ D*a)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
