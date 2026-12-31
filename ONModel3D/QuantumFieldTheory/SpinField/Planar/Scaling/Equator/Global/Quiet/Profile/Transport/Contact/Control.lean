module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Contact.Rate
import Mathlib.Tactic.Linarith

/-! A uniform physical translation bound under the prepared
primitive and tensor estimates at the selected hole. -/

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
open Real
open Filter
variable {ξ L M d J : ℝ} {x : Point 2} {ν : Grid.Law} {V : ℝ → Raw}
variable {b y N : ℝ}

def TranslatesPoint (F : Frame) (u D : ℝ) :=
  ∀ {x : Point 2} {r : ℕ}, ‖x‖ ≤ F.ρ → 4096*Count.inner (exp F.t) u ≤ r →
    ∀ i : Fin 3, prediction (derivative F x i - F.translation u i * F.point x) r ≤ D

theorem contact (hν : IsFreeBoundaryState betaChi ν) (hP : 0 < P) (hH : 0 < H) :
    ∃ L > (0:ℝ), ∃ N : ℝ, ∀ {F : Frame} {ξ u b y D : ℝ} {V : ℝ → Raw},
      F.ν = ν → TestedTranslation ν hν V ξ 4 F.t → Time F u ξ b y → N ≤ exp y →
      Located F.ν (V F.t) F.t u D →
      F.V = vector (spacing F.t) (V F.t) → (∀ σ, (V F.t σ).IsSymm) →
      (∃ Q, Count.Prepared (exp F.t) u Q (H*exp (-b)) F.A F.defect) →
      Insertion.Entries (exp F.t) u (P*exp y) (Count.corrected (spacing F.t) (V F.t) F.A) →
      TranslatesPoint F u (L * exp (-(b/2))) := by
  obtain ⟨C,_,K,hK,J,hJ,ht⟩ := read_contact hν
  obtain ⟨U,B,hw⟩ := Insertion.sensor_wall hν
  have hB := hw.positive
  refine ⟨_,price_pos hK hJ hP hH hB C,max 131072 (2*U),?_⟩
  intro F ξ u b y D V he ht' hs hN hl hV hv hd hU x r hx hr i
  have ha := aligned (F := F) hs.positive hl.room
  have hm : 1 ≤ 2*F.ρ*exp F.t := by
    have h₁ := mul_le_mul_of_nonneg_right hs.lattice (exp_pos F.t).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h₁
    linarith only [h₁]
  obtain ⟨ho,_,hp⟩ := hw.compare he hl.time hs.smooth (by have := hs.smooth; positivity)
    hm hl.radius (hs.cover (max_le_iff.mp hN).2) (by linarith only [hx] : ‖x‖+F.ρ ≤ 2*F.ρ)
  have hb := hp.trans (mul_le_mul_of_nonneg_left hs.magnetic hB.le)
  exact (ht he ht' hs.log_hole ha hr hs.smooth hs.small (hs.near (max_le_iff.mp hN).1 hx)
    ho hb hl hV hv hd hU i).trans (hs.price_le ha hK hJ hP hH hB C)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
