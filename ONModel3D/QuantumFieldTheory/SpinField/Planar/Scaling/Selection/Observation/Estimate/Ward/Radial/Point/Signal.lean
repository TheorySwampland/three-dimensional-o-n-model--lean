module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Point.Window

/-! The selected wall component detects failure of scale invariance.
One free-state observable works for every choice of magnetic probe. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External.Shell

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Equator.Peak.Wall (Template terminal)
open Selection Selection.Observation Selection.Observation.Estimate
open Observation.Estimate.Discrete (signal_nonneg vector Raw)
open Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Observation.Estimate.Ward.Radial (window_of_nonstationary)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

/-- The wall time lies in an open interval of fixed width centered on
the realizing time. The lower bound is on a single prediction before
the envelope and the power-three comparison are applied. -/
theorem detects_motion (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A : ℝ),
      let V := trajectory ν k hk D α κ A
      ∃ T : Template (Discrete.signal V), T.A = 3 ∧
      (∀ t, ∃ j, T.X t = vector (Speed.spacing t) (V t) j) ∧
      ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
      ∀ Q ∈ clusterLaws ν S p, ¬ Scales Q (-Observation.rate Q p) →
        ∃ ε > (0:ℝ), ∃ R > (0:ℝ), ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
          Tendsto (law ν S (probeUnit ν S p) ∘ Speed.spacing ∘ t) atTop (𝓝 Q) →
            ∀ᶠ j in atTop, ∃ s, |s-t j| < R ∧ ε < prediction (T.X s) (terminal s) := by
  obtain ⟨α,γ,D,_,_,hα,hα',hγ,hγ',_,_,_,_,_,hk⟩ := speed hν
  obtain ⟨k,hk',hk⟩ := (hk.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4:ℝ))).exists
  let A := 2 / γ
  let κ := γ / 12
  have hA : 0 < A := by unfold A; positivity
  have hAγ : 1 < A*γ := by rw [show A*γ = 2 from div_mul_cancel₀ _ hγ.ne']; norm_num
  have hκ : Parameters α κ :=
    ⟨hα,hα'.le,by unfold κ; positivity,by unfold κ; linarith only [hγ']⟩
  have hs : κ*A*3 < 1 := by unfold κ A; field_simp; norm_num
  let ξ := (1/200 * (α/20) * κ) / 2
  have hξ : 0 < ξ := by unfold ξ κ; positivity
  have hδ : ξ < 1/200 * (α/20) * κ := half_lt_self (by unfold κ; positivity)
  let V := trajectory ν k hk D α κ A
  obtain ⟨_,⟨T,hT,hj⟩,K,hK,hb⟩ := (hk' hk).2 A κ ξ hA hAγ hκ hs hξ hδ
  refine ⟨k,hk,D,α,κ,A,T,hT,hj,?_⟩
  intro S p hS hp Q hQ hn
  obtain ⟨η,hη,hv⟩ := hb hS hp
  obtain ⟨t₀,h₀,hB,hv⟩ := (T.read.and (hK.and hv)).exists
  obtain ⟨ε,he,R,hR,hw⟩ := window_of_nonstationary hν hS hp hQ
    (half_pos hη) (half_pos hξ) (fun t _ => signal_nonneg V t) hB.1
    (hv _ (half_pos hη).le (half_lt_self hη) _ (half_lt_self hξ)) hn
  refine ⟨ε/T.A,div_pos he T.pos,R,hR,fun t ht hy => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp T.read
  filter_upwards [hw t ht hy, ht.eventually_ge_atTop (N+R)] with j h hlate
  obtain ⟨s,_,hw,hs⟩ := h
  refine ⟨s,hw,(div_lt_iff₀' T.pos).mpr (hs.trans_le (hN s ?_))⟩
  linarith only [(abs_lt.mp hw).1,hlate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External.Shell
