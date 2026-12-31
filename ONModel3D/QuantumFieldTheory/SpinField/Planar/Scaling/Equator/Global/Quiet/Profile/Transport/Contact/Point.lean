module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Contact.Bounded
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Use the measured translation at physical radius u and
replace its solenoidal velocity by the radial mask. All
prices are at a genuine integer wall beyond the mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Observation.Estimate.Discrete.Common
open Displacement (step)
open Response (mesh mesh_val)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open OrderedPhase.Wick (axisDerivative)
open Insertion (Frame)
open Rigid.Special.WallFilter
open Real (exp)

variable {F : Frame} {n : ℕ} {i : Fin 3} {u K : ℝ} {U : Raw}
open Rigid.Special.Source.Flux (layer_price)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
variable {r : ℕ} {P C H B e : ℝ} {X Y : Observable} {s : Stream i}
open Insertion (Located SensorWall)
open Rigid.Special.Source.Insertion (point_bounded)
open Equator.Peak.Wall (terminal)
open Selection.Speed (error)
open Real (log)
open Filter
variable {ξ L M d J : ℝ} {x : Point 2} {ν : Grid.Law} {V : ℝ → Raw}

theorem read_contact (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∀ {F : Frame} {ξ u B H e P : ℝ}
      {V : ℝ → Raw} {x : Point 2} {r : ℕ},
      let n := terminal (log u + F.t)
      let l := Count.inner (exp F.t) u
      F.ν = ν → TestedTranslation ν hν V ξ 4 F.t →
      |log u| ≤ F.t^ξ/2 → Aligned F u n → 4096*l ≤ r →
      0 < F.ρ → F.ρ ≤ 1 → F.ρ + ‖x-halfStep (spacing F.t)‖ ≤ u/32768 →
      F.Covers x (box l) → prediction (F.point x) l ≤ B →
      Located F.ν (V F.t) F.t u H →
      F.V = vector (spacing F.t) (V F.t) → (∀ σ, (V F.t σ).IsSymm) →
      (∃ D, Count.Prepared (exp F.t) u D e F.A F.defect) →
      Insertion.Entries (exp F.t) u P (Count.corrected (spacing F.t) (V F.t) F.A) →
      ∀ i : Fin 3, prediction (derivative F x i - F.translation u i * F.point x) r ≤
        J * F.ρ⁻¹^11 * error ξ F.t^((4:ℕ):ℝ) + fluxPrice F n C K P e B := by
  obtain ⟨C,hC,hc⟩ := pin Current.bounded_twist
  obtain ⟨K,hK,hk⟩ := stream_bound
  obtain ⟨J,hJ,hj⟩ := sensor_reading hν
  refine ⟨C,hC,K,hK,J,hJ,?_⟩
  intro F ξ u B H e P V x r n l he ht hv h hr hρ hu hx ho hb hl hV hs hF hU i
  obtain ⟨D,hd⟩ := hF
  have hl' : u * exp F.t ≤ 128 * (l:ℝ) := (Count.inner_bounds h.large).2.2
  have hw : 16*n ≤ r := by
    have hm : 16*(n:ℝ) ≤ 4096*l := by
      linarith only [hl',h.lower,Nat.cast_nonneg (α := ℝ) l]
    exact le_trans (by exact_mod_cast hm : 16*n ≤ 4096*l) hr
  have hv' : |log u + F.t - F.t| ≤ F.t^ξ/2 := by rwa [add_sub_cancel_right]
  have hp := hj he ht hv' h.index hw (h.length.2.trans hl.radius.2) hρ hu
    (by linarith only [hx,h.length.1] : F.ρ + ‖x-halfStep (spacing F.t)‖ ≤
      ratio (spacing F.t) n / 16384) i
  obtain ⟨h₁,h₂⟩ := flux_price h hC hc hr hK (hk i) hd hU hV hs
    (point_bounded hρ _) (Frame.point_support hρ ho) hb
  have h₃ := marked_bounded hρ id hl n x i
  have ha := (prediction_add_le h₃ h₁ r).trans (add_le_add hp h₂)
  rw [sub_mul,sub_add_sub_cancel] at ha
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
