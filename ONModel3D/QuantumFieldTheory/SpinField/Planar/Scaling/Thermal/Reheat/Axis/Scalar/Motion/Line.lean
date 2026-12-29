module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Displace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Symmetry

/-! A single solenoidal motion realizes the logarithmic pair
derivative. Once conservation holds off the magnetic points,
its work equals that of every sufficiently small cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

open NonGaussian.Harmonic.Pair (axisPoint)
open Equator.Rigid (line)

variable {Q : FieldLaw 2} {F : Entries} {r : ℝ}

theorem Ward.line (h : Ward Q F) (d : PairLaw F r) (hr : 0 < r)
    (hz : ∀ t > (0:ℝ), ∀ p : Probe, divergence F t p = 0) :
    ∃ b : ℝ, HasDerivAt (fun t => line Q (r * Real.exp t)) b 0 ∧
      Tendsto (shiftWork F r) (𝓝[>] 0) (𝓝 b) := by
  let p := axisPoint r
  let s := r/4
  let v := velocity p s
  let y : Config 2 2 := ![0,p]
  let u : Config 2 2 := fun k j => v j (y k)
  have hs : 0 < s := by unfold s; positivity
  have hp : radius p = r := radius_axis hr
  have hne : (0:Point 2) ≠ p := by
    intro he
    have ht : 0 < radius p := hr.trans_eq hp.symm
    rw [← he] at ht
    norm_num [radius] at ht
  have hc : Continuous (fun x => radius (x-p)) :=
    Stress.Geometry.continuous_radius.comp (continuous_id.sub continuous_const)
  have hv : Solenoidal v :=
    ⟨velocity_smooth p s,velocity_compact p hs,velocity_divergence p s⟩
  have h₀ (j : Fin 3) : v j =ᶠ[𝓝 0] fun _ => 0 := by
    have he : 2*s < radius (0-p) := by
      rw [zero_sub,Stress.Geometry.radius_neg,hp]
      unfold s
      linarith
    exact (hc.continuousAt.tendsto.eventually_const_lt he).mono fun _ hx => velocity_outer hs hx j
  have h₁ (j : Fin 3) : v j =ᶠ[𝓝 p] fun _ => p j := by
    have he : radius (p-p) < s := by simpa [radius] using hs
    exact (hc.continuousAt.tendsto.eventually_lt_const he).mono fun _ hx => velocity_inner hs hx j
  have hy : y ∈ zone v u := by
    refine ⟨Matrix.injective_pair_iff_ne.mpr hne,?_⟩
    intro k j
    fin_cases k
    · change v j =ᶠ[𝓝 0] fun _ => v j 0
      rw [(h₀ j).eq_of_nhds]
      exact h₀ j
    change v j =ᶠ[𝓝 p] fun _ => v j p
    rw [(h₁ j).eq_of_nhds]
    exact h₁ j
  have hd := h (fun _ => 0) v hv y u hy
  refine ⟨_,line_derivative_of_velocity (Q := Q) (r := r) (v := v)
    (fun j => (h₀ j).eq_of_nhds) (fun j => (h₁ j).eq_of_nhds) hd,?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with t ht
  exact (d.shift_work hr hz ht.1 (by linarith only [ht.2]) v
    (fun j => (hv.smooth j).of_le (by simp)) hv.compact h₀ h₁).symm

theorem Ward.pair (h : Ward Q F) (hd : ∀ r > (0:ℝ), PairLaw F r)
    (hs : ∀ r > (0:ℝ), PairSwap F r)
    (hf : ∀ r > (0:ℝ), Small (blowUp (pairTensor F r) 0) atTop)
    (hn : ∀ r > (0:ℝ), sameGerm Q F r 0 0)
    (hz : ∀ t > (0:ℝ), ∀ p : Probe, divergence F t p = 0) :
    PairWard Q F :=
  PairWard.of_swap hd hf hn (fun r hr => h.line (hd r hr) hr hz) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion
end
