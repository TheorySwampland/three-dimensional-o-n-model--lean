module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Remote

/-! The free second moment of a displacement saves the square root of its relative length. The location can be anywhere in the inner half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Displacement (step step_mem add_mem)
open QFTInfra.LatticeMaximalCorrelation (incr shift)
open Filter
variable {i : Fin 2} {x y : Site}

open Real
open Thermal.Exclusion.Wall.Prediction (pin)

theorem displaced (a : Growth ν α C) (ht : Current.BoundedTwist) :
    ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2*r ≤ N → ∀ x ∈ box r, ∀ i,
      Good N (predict N (spinAt x i) - predict N (Single.spin i))
        (B * leg ν N * √((r:ℝ)/N)) := by
  obtain ⟨H,hH,hp⟩ := pin ht
  obtain ⟨M,hM,hm⟩ := Single.center_upper a hH hp
  obtain ⟨K,hK,hk⟩ := gradients a ht
  have hC := a.constant_pos
  let T := M * (C*3)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨√(2*T*3*K),by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 2] with N hn hN r hr x hx i
  have hp := leg_pos a.free N
  have hs := Critical.Cut.box_subset (show r ≤ N/2 by omega)
  have h₁ := remote a hm hM hN (hs hx) i
  have h₂ := remote a hm hM hN (WallGate.origin_mem _) i
  have h₃ : prediction (spinAt x i - Single.spin i) N ≤ 3*r*(K*leg ν N / N) :=
    path hx (by positivity) fun y hy j => hn y (hs hy) i j
  have he : predict N (spinAt x i - Single.spin i) =
      predict N (spinAt x i) - predict N (Single.spin i) := by
    simpa only [one_smul] using linear (continuous_spinAt x i) ((Single.spin_local r).continuous i) N 1
  rw [← he]
  refine square (B := 2*T*leg ν N) ((continuous_spinAt x i).sub ((Single.spin_local r).continuous i))
    ?_ (by omega) ?_ (by positivity) h₃ ?_
  · intro σ τ h
    have hx' := Critical.Cut.box_subset (show r ≤ N by omega) hx
    rw [Pi.sub_apply,Pi.sub_apply,spinAt_local hx' i h,((Single.spin_local N).support i h)]
  · intro σ
    rw [he,Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (h₁ σ) (h₂ σ)).trans_eq
      (show T*leg ν N + T*leg ν N = 2*T*leg ν N by ring))
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
