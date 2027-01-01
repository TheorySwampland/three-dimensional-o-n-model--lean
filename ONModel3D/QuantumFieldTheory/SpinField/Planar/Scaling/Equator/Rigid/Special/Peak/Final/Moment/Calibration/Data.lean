module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Keep the power of the source height in the magnetic coefficients while taking a uniform Hölder estimate for the local insertion. -/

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

theorem data (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω)
    (d : Range 1 ρ L c x m) (hw : 1 ≤ w.f) (hB : Chart.plain K+1 ≤ B) :
    SourceData (F.source (cut w.f) ω) 0 B (Chart.price K) := by
  have he : Test 1 x 0 := by
    constructor
    · intro y hy
      exact False.elim (hy rfl)
    · simp
    intro y z
    simp only [Pi.zero_apply,sub_zero,abs_zero]
    exact rpow_nonneg (div_nonneg dist_nonneg zero_le_one) _
  exact Chart.perturb h s d hw hB he le_rfl

theorem field_decay (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω)
    (d : Range 1 ρ L c x m) (hw : 1 ≤ w.f) (hg : Test 1 x g) (ht : S.σ ≤ 1/8) :
    Decay S.σ (Chart.expense K L) c (F.source (cut w.f) ω) := by
  have he := Chart.geometry h s d hw (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hg ht
  simpa only [affine,zero_smul,add_zero] using he

def amplitude (K ρ L : ℝ) := Chart.plain K * ρ^(9/4:ℝ) * (8*L^2)^3

theorem amplitude_pos (hk : 1 ≤ K) (hr : 0 < ρ) (hl : 1 ≤ L) :
    0 < amplitude K ρ L := by
  have := Chart.plain_pos hk
  have := zero_lt_one.trans_le hl
  unfold amplitude
  positivity

theorem amplitude_le (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω)
    (d : Range 1 ρ L c x m) (w : Window) (y : Point 2) :
    |F.source (cut w.f) ω y| ≤ amplitude K ρ L * depth (y-c)^(-(17/4:ℝ)) := by
  refine (Chart.source h s d w y).trans ((mul_le_mul_of_nonneg_left (min_le_right 1 ((8*L^2)^3*decay (y-c)))
    (Chart.amplitude_pos h.price.1 d.unit.1).le).trans_eq ?_)
  rw [amplitude,mul_assoc _ ((8*L^2)^3)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
