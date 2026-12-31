module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Time.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Window.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A physical-grid translation bound for arbitrary compact
windows within the flat part of the stream. The right hand
side is uniform on sets bounded in the displayed seminorms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Rigid.Special.WallFilter
open Selection.Network.Eliminate.Origin.Cap
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Selection.Speed (error)
open Real (exp log)
open Linear (Entries)
open scoped Topology

variable {i : Fin 3} {n : ℕ} {x : Point 2}
variable {ν : Grid.Law} {α κ A β P c C ρ D ξ K ε : ℝ} {k : ℕ} {V : ℝ → Raw}

open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open Law (scales)

def windowCost (i : Fin 3) (f : RealTest) :=
  Probe.mass f + (SchwartzMap.seminorm ℝ 0 7 (axisDerivative i f) + SchwartzMap.seminorm ℝ 0 7 f)

private theorem window_bound {B L E h : ℝ} (hB : 0 < B) (hL : 0 < L) (hh : 0 < h)
    (hp : L*(1+B) * h^((7:ℕ):ℝ) ≤ 1/2 * E) (i : Fin 3) (f : RealTest) :
    Probe.mass f * E + L * (loss (axisDerivative i f) h + B * loss f h) ≤ windowCost i f * E := by
  let P := SchwartzMap.seminorm ℝ 0 7 (axisDerivative i f)
  let Q := SchwartzMap.seminorm ℝ 0 7 f
  have hP : 0 ≤ P := apply_nonneg _ _
  have hQ : 0 ≤ Q := apply_nonneg _ _
  rw [Real.rpow_natCast] at hp
  have hm : L*h^7 ≤ E := by nlinarith only [hp,mul_pos hL (pow_pos hh 7),mul_nonneg (mul_pos hL hB).le (pow_pos hh 7).le]
  have hn : L*B*h^7 ≤ E := by nlinarith only [hp,mul_pos hL (pow_pos hh 7),mul_pos (mul_pos hL hB) (pow_pos hh 7)]
  rw [windowCost,add_mul,add_mul,loss,loss,abs_of_pos hh]
  refine add_le_add le_rfl ?_
  change L * (P*h^7 + B*(Q*h^7)) ≤ P*E + Q*E
  linarith only [mul_le_mul_of_nonneg_left hm hP,mul_le_mul_of_nonneg_left hn hQ]

theorem Stream.test (s : Stream i) (hν : IsFreeBoundaryState betaChi ν)
    (hp : Parameters α κ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hδ : ξ < 1/200 * (α/20) * κ) (hw : TensorWindow V ξ)
    (hb : ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, error ξ t ≤ u →
      let n := ⌊u * exp t⌋₊
      Entries n (V t) (Change.bulk (V t) n))
    (hg : ∀ᶠ t : ℝ in atTop, ∀ v : ℝ, |v-t| ≤ t^ξ/2 →
      let n := terminal v
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {r : ℕ} {x : Point 2}, 16*n ≤ r → ‖x‖ ≤ 1/16384 → ∀ d,
        Stress.Fixed.prediction (moving z (mesh n) h x (0,i) d -
          s.read n (V t) * signal z (mesh n) h x d) r ≤ error ξ t ^ K)
    (hK : 0 < K) :
    ∀ᶠ t : ℝ in atTop, ∀ v : ℝ, |v-t| ≤ t^ξ/2 →
      let n := terminal v
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {r : ℕ} {f : RealTest}, 16*n ≤ r → ∀ hf : HasCompactSupport ⇑f, Near f → ∀ d,
        Stress.Fixed.prediction (offset (s.read n (V t)) z n i d f hf 0) r ≤
          windowCost i f * error ξ t ^ K := by
  obtain ⟨B,hB,ht⟩ := short_entries hξ hw hb
  obtain ⟨L,hL,hl⟩ := s.window hν
  have ht' : Tendsto (fun t : ℝ => terminal (t/2)) atTop atTop :=
    tendsto_terminal.comp (tendsto_id.atTop_div_const two_pos)
  have hu := (reportScale_bound hp.alpha hp.kappa).tendsto_zero.eventually_le_const
    (by norm_num : (0:ℝ) < 1/131072)
  have hc := eventually_forall_ge_atTop.mpr
    (hl.and (room.and (hu.and (scales hp (le_refl (0:ℝ))))))
  filter_upwards [hg,ht,Change.late hξ' 1,ht'.eventually hc,eventually_ge_atTop (0:ℝ),
    report_small hp hξ hδ (by norm_num : (0:ℝ) < ((7:ℕ):ℝ)) (L*(1+B)) hK]
    with t hg' ht₁ ht₂ hc' ht₀ he v hv n z r f hR hf hn d
  have hv' : t/2 ≤ v := by linarith only [ht₂,(abs_le.mp hv).1,ht₀]
  have hle : terminal (t/2) ≤ n := Nat.floor_mono (Real.exp_le_exp.mpr hv')
  obtain ⟨hl',hr,hu',hs⟩ := hc' n hle
  have hsm : Smearing n (reportScale α κ n) := by
    refine ⟨hr,?_,hu'⟩
    rw [mesh_val hr.index_pos,inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hr.index_pos)]
    linarith only [hs.length]
  exact (hl' hsm hR hB.le (ht₁ v hv) hf hn (fun _ h => hg' v hv hR h d)).trans
    (window_bound hB hL hs.spacing (he v hv') i f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
