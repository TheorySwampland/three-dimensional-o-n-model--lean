module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Time.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Axis.Prediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Translate a sensor at the short mesh while retaining
the original tensor. The two observation times share the
same magnetic normalization throughout the comparison. -/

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

theorem Stream.move (s : Stream i) (hν : IsFreeBoundaryState betaChi ν)
    (hp : Parameters α κ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hδ : ξ < 1/200 * (α/20) * κ) (hI : Change.Interval V α κ ξ)
    (hb : ∀ᶠ t : ℝ in atTop, ∀ u : ℝ, error ξ t ≤ u →
      let n := ⌊u * exp t⌋₊
      Entries n (V t) (Change.bulk (V t) n))
    (hε : 0 < ε) (D : ℝ)
    (hg : ∀ᶠ t : ℝ in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {r : ℕ} {x : Point 2}, 16*n ≤ r → ‖x‖ ≤ 1/16384 → ∀ d,
        Stress.Fixed.prediction (moving z (mesh n) h x (0,i) d -
          s.read n (V t) * signal z (mesh n) h x d) r ≤ D * h^ε)
    (hK : 0 < K) :
    ∀ᶠ t : ℝ in atTop, ∀ v : ℝ, |v-t| ≤ t^ξ/2 →
      let n := terminal v
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {r : ℕ} {x : Point 2}, 16*n ≤ r → ‖x‖ ≤ 1/16384 → ∀ d,
        Stress.Fixed.prediction (moving z (mesh n) h x (0,i) d -
          s.read n (V t) * signal z (mesh n) h x d) r ≤ error ξ t ^ K := by
  obtain ⟨J,hJ,hj⟩ := marked_price hν hp
  obtain ⟨L,hL,hl⟩ := Traction.smooth_bound s.P
  let B := 2*J*2048^3*9*(6*L)
  have hB : 0 < B := by unfold B; positivity
  have ht : Tendsto (fun t : ℝ => t/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hall := eventually_forall_ge_atTop.mpr
    (hg.and ((inner_local hξ hb).and (tendsto_terminal.eventually (room.and hj))))
  filter_upwards [ht.eventually hall,report_small hp hξ hδ hε D hK,Change.late hξ' 1,
    short_difference hp hξ hξ' hδ hI hb B hB hK,eventually_ge_atTop (0:ℝ)]
    with t h₁ h₂ h₃ h₄ ht₀ v hv n h z r x hw hx d
  have hv' : t/2 ≤ v := by linarith only [h₃,(abs_le.mp hv).1,ht₀]
  obtain ⟨hg',hu,hr,hj'⟩ := h₁ v hv'
  have hn : 0 < n := by
    have ha : 256*inner n ≤ n := hr.inner_le
    have hb' : 1 ≤ inner n := hr.inner_pos
    omega
  have he := Selection.Speed.error_pos ξ t
  have hD : 0 ≤ error ξ t ^ K / B := by positivity
  have hfee := array_fee (T := Linear.strain n s.P) hr hD (h₄ v hv)
    (by positivity : 0 ≤ 6*L) (fun _ => Stokes.strain_bound s.P _ (fun a b => hl a b 2 (by decide) _))
  let Z := signal z (mesh n) h x d
  let U := moving z (mesh n) h x (0,i) d
  have hz : IsBoundedObservable Z := .of_continuous (continuous_signal ..)
  have hm : IsBoundedObservable U := .of_continuous (continuous_moving ..)
  have hread : IsBoundedObservable (s.read n (V v)) :=
    IsBoundedObservable.finsetSum _ (fun a => (hu.contract (Linear.strain n s.P a)).1.translate a) _
  have hread' := hfee.assemble (band n)
  rw [s.read_eq hn] at hread'
  have hprice := hj' hfee (by positivity) hw (hr.annulus (band_outer n) (band_inner n)) hx d
  rw [s.read_eq hn] at hprice
  have hsub : U - s.read n (V t) * Z =
      U - s.read n (V v) * Z + s.read n (V v - V t) * Z := by
    rw [Stream.read,Stream.read,Stream.read,Linear.read_sub,sub_mul]
    abel
  rw [hsub]
  refine (prediction_add_le (hm.sub (hread.mul hz)) (hread'.mul hz) _).trans
    ((add_le_add ((hg' hw hx d).trans (h₂ v hv')) hprice).trans_eq ?_)
  unfold B
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
