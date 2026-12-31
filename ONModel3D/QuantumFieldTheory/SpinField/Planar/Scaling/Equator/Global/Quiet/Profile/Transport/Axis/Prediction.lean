module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Axis.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Linear.Prediction

/-! Translation by one coordinate in the measured grid unit.
The predictor may stand on any more distant cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Rigid.Special.WallFilter
open Selection.Network.Eliminate.Origin.Cap
open scoped Topology ContDiff

variable {i : Fin 3} {n : ℕ} {x : Point 2}

open Mesh.Root (Nets)
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete.Change
open Law (scales)

variable {ν : Grid.Law} {α κ A β P c C ρ D : ℝ} {k : ℕ}

def Stream.read (s : Stream i) (n : ℕ) (Y : Raw) :=
  Linear.read n Y (Linear.strain n s.P)

theorem Stream.read_eq (s : Stream i) (hn : 0 < n) (Y : Raw) :
    Score.assemble n (restrict (band n) (array n Y (Linear.strain n s.P))) = s.read n Y := by
  rw [Stream.read,Linear.read_eq hn]
  refine congrArg (Score.assemble n) ?_
  funext a σ
  by_cases ha : a ∈ band n
  · rw [restrict,ite_eq_left ha]
    rfl
  rw [restrict,ite_eq_right ha,s.strain_zero hn ha]
  simp [contraction]

theorem Stream.prediction (s : Stream i) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform 1 ν W k D β P)
    (hc₀ : 0 < c) (hC₀ : 0 < C) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c C) :
    ∃ ε > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let g := reportScale α κ
      let h := g n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let Y := reading (Grid.Net.reading W ν (Grid.heights k D) k) g A n
      ∀ {r : ℕ} {x : Point 2}, 16*n ≤ r → ‖x‖ ≤ 1/16384 → ∀ d,
        prediction (moving z (mesh n) h x (0,i) d - s.read n Y * signal z (mesh n) h x d) r ≤
          L * h^ε := by
  obtain ⟨K,hK,hB⟩ := Traction.smooth_bound s.P
  obtain ⟨ε,hε,L,hL,he⟩ := linear_prediction hν W hk hc hr hp hA hsize hβ hP hu hc₀ hC₀ hρ hv hK
  have hw := Response.Local.width_tendsto (reportScale_bound hp.alpha hp.kappa) A
  refine ⟨ε,hε,L,hL,?_⟩
  filter_upwards [he,eventually_gt_atTop 0,
    hw.eventually_le_const (by norm_num : (0:ℝ) < 1/1024)]
    with n h₁ hn h₂ g h z Y r x ht hx d
  have hz := h₁ ht s.supported (s.region hn h₂ hx) (band_outer n) (band_inner n) hx hB d
  rw [residual,s.read_eq hn] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
