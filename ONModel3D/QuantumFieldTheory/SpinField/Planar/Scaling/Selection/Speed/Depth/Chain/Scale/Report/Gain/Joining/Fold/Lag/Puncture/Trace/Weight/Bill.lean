module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Weight.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Weight.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One exponent for the gross bound and a later tolerance suffice for the entire two-arm estimate. All choices are uniform in the measured table and the sensor scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Weight

open Filter Real WordJet
open Expense (Price)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k c : ℕ} {α C ε M K B η μ G h : ℝ} {p : Site}
    {w : Price ν m ε}

variable {σ δ τ : ℝ}

set_option maxHeartbeats 1100000 in
theorem budget (w : Price ν m ε) (hσ : σ ∈ Set.Ioc (0:ℝ) 1) (hμ : 0 < μ)
    (hs : 4*ε*c ≤ μ/2) (hC : 0 < C) (hG : 0 ≤ G) (k P L₀ : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {d R l : ℕ} {h : ℝ},
      0 < R → R ≤ d → (d:ℝ) ≤ C*R → 1 ≤ h → h ≤ exp (L₀*(j:ℝ)) →
      (l:ℝ) ≤ (j:ℝ)^(P+1)*h →
      let H := bound c L₀ G
      let K := Route.gross (c*j) (h^3*exp (G*j))
      let η := exp (-target H δ*j)
      K ≤ exp (H*j) ∧ η*K ≤ exp (-δ*j) ∧ ∀ L : ℕ,
        (h^3)⁻¹*((Route.price w (c*j) (initial ν L d j μ)*unit ν L R)^2*
            ((l:ℝ)/R)^σ + Route.tail k η K) ≤
          exp (8*μ*j)*(h^3)⁻¹*(h/d)^σ + exp (-δ*j) := by
  filter_upwards [eventually_ge_atTop 1,price w hμ hs C,
    Merge.scale hσ hμ P hC,tail (bound c L₀ G) δ k] with
    j hj hp hh ht d R l h hR hd hC' ho hv hl H K η
  have hK := gross hj c L₀ G ho hv
  have hK' : 0 ≤ K := by
    have h₀ := zero_le_one.trans ho
    unfold K Route.gross
    positivity
  refine ⟨hK,small (bound_one c L₀ hG) hK,fun L => ?_⟩
  have hu := hh hR (hR.trans_le hd) ho hl hC'
  have hB : 0 ≤ Route.price w (c*j) (initial ν L d j μ)*unit ν L R :=
    mul_nonneg (mul_nonneg (exp_pos _).le (initial_pos w ..).le) (unit_pos w.growth ..).le
  exact gain le_rfl hμ.le hB (hp hR hd hC' L)
    (rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) hu ho
    (ht _ hK' hK) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Weight
end
