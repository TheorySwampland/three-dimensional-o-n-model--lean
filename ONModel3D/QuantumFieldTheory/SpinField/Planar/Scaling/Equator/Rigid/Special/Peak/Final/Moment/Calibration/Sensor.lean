module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Integrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! State the two summation estimates at one site, keeping the decay with respect to the center in their common constant. -/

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

def delta (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ) (z : Site) :=
  (Source.Insertion.drift F.ν (F.t+ω 0)/a*f 0*g 0)*cov F f (F.point 0) (leg F a w.v z f ω) +
  (Source.Insertion.drift F.ν (F.t+ω (F.position z))/a*f (F.position z)*g (F.position z))*
    cov F f (leg F a w.u 0 f ω) (F.point (F.position z))

def inner (F : Frame) (z : Site) := min 1 ‖F.position z‖

def reach : ℝ := 10^10
theorem reach_one : 1 ≤ reach := by unfold reach; norm_num
theorem reach_pos : 0 < reach := zero_lt_one.trans_le reach_one

def record (F : Frame) (w : Window) (J Y : Site → ℝ) (i : Fin 3) (z : Site) :=
  J z * coefficient F w.a w.L i z * Y z

structure Profile (F : Frame) (w : Window) (c x : Point 2) (Y : Site → ℝ) (K β : ℝ) : Prop where
  lower : 0 < w.a
  upper : 0 < w.L
  mesh : 128 ≤ w.a * exp F.t
  positive : 0 ≤ F.t
  nonneg : 0 ≤ K
  power : 0 < β
  nearby : ∀ z, w.a ≤ ‖F.position z‖ → ‖F.position z‖ ≤ 4*w.L →
    ‖F.position z‖ ≤ reach → |Y z| ≤ K*(inner F z)^(-(31/8:ℝ))
  remote : ∀ z, reach ≤ ‖F.position z‖ → ‖F.position z‖ ≤ 4*w.L →
    ‖F.position z‖*|Y z| ≤ K*(proximity F c z)^(-3-β)
  localized : ∀ z, Y z ≠ 0 → ‖x‖ ≤ 1 ∨ dist (F.position z) x ≤ 1

theorem delta_localized (hg : Test 1 x g) (hz : delta F w a f ω g z ≠ 0) :
    ‖x‖ ≤ 1 ∨ dist (F.position z) x ≤ 1 := by
  by_cases h : g 0 = 0
  · have hl : g (F.position z) ≠ 0 := by
      intro he
      apply hz
      simp [delta,h,he]
    exact Or.inr (by rw [dist_comm]; exact Chart.near_support hg hl)
  exact Or.inl (by simpa only [dist_zero_right] using Chart.near_support hg h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
