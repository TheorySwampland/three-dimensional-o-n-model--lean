module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.State
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Translate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance
import Mathlib.Tactic.Linarith

/-! Positive time translation of a wave can be performed before
projection. The shift estimate therefore survives projection to
the physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction (radius)
open Sphere (weight_pos weight_integrable smooth_weight weight_le)
open Planar.Recovery.Plane (future)
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space planeSpace futureSpace project supported stationary reflected_complex)
open Planar.Recovery.Plane.Embedding (translation pull)
open Selection.Letter.Packet.Field.Annulus (move_info)
open Sphere (wave wave_ae wave_future half)
open Real (exp)

variable {Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hn in
theorem through {v : Point 2} (hv : 0 ≤ v 0)
    {x : Lp ℂ 2 Q.toMeasure} (hx : x ∈ futureSpace Q) :
    translation hν hS ha hl v (project Q x) =
      project Q (pull (stationary hν hS ha hl v) x) := by
  have hf := stationary hν hS ha hl v
  have hh : pull hf x ∈ futureSpace Q := by
    apply Sphere.transport hf (move_info v ?_) hx
    intro w hw
    change 0 < w 0 - v 0 at hw
    exact show 0 < w 0 from by linarith
  refine ext_inner_left ℂ fun y => ?_
  have hy := supported hν hS ha hl hn y.property
  have he := Sphere.translated_inner hν hS ha hl hn hy hx hv
  have hp : project Q y.val = y :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr y.property)
  rw [reflected_complex hν hS ha hl hn hy hh,hp] at he
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y _).trans he

variable {c Δ s : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (Q.map fun ω => c • ω))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1)

def bound (T : ℝ) := Real.sqrt (errorBound (scale hu) (2*budget Δ) T (2*T))

theorem wave_dist (T : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    let W := wave hu hm (dimension hΔ) T
    ‖pull (stationary hν hS ha hl (tick s)) W - W‖ ≤ bound hu T * s := by
  let W := wave hu hm (dimension hΔ) T
  have hv := stationary hν hS ha hl (tick s)
  have h : ⇑(pull hv W) =ᵐ[Q.toMeasure] fun ω => (exp (T*advance hu s ω) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving W hv).trans
      (hv.quasiMeasurePreserving.ae_eq_comp (wave_ae hu hm (dimension hΔ) T))
  have he := Planar.Recovery.Plane.Embedding.Local.cost h (wave_ae hu hm (dimension hΔ) T)
  rw [dist_eq_norm] at he
  refine (Real.le_sqrt_of_sq_le (he.trans_le (wave_bound hu hm hΔ hv hs T))).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg s),Real.sqrt_sq hs.1.le,bound]

private theorem norm_scaled {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L : H →L[ℂ] H) (d : ℝ) (y : H) :
    ‖L ((exp d : ℂ) • y) - (exp d : ℂ) • y‖ = exp d * ‖L y - y‖ := by
  rw [map_smul,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]

include hn in
theorem state_dist (T : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    let x := Sphere.state hu hm (dimension hΔ) T
    ‖translation hν hS ha hl (tick s) x - x‖ ≤
      exp (-(Sphere.free hu T)/2) * bound hu T * s := by
  dsimp only [Sphere.state,Sphere.prepared]
  rw [norm_scaled,
    through hν hS ha hl hn (show 0 ≤ tick s 0 by rw [tick_time]; exact hs.1.le)
      (wave_future hu hm (dimension hΔ) T),← map_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((planeSpace Q).norm_orthogonalProjectionOnto_apply_le _).trans
    (wave_dist hν hS ha hl hu hm hΔ T hs)) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
