module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity.Strong.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Leg.Definition

/-! Uniform approximation on a common compact support gives strong
convergence of the actual magnetic readings in the normalized law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity

open Critical Filter MeasureTheory Metric QFTInfra.Foundation
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field.Radial (System)
open scoped Topology

variable {Q : FieldLaw 2} {Δ : ℝ} {L : ℕ} {ψ f : RealTest}

/-- The finite lattice partition approximates the original field
reading in the normalized ambient Hilbert space. -/
theorem strong (s : System Q Δ) (hL : 0 < L)
    (hn : ∀ y, 0 ≤ ψ y) (hψ : tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)})
    (hp : ∀ y : Point 2,
      HasSum (fun i : Site => ψ (y-(L:ℝ) • Stress.Fixed.Construction.Mesh.Root.embed i)) 1)
    (hf : tsupport ⇑f ⊆ {x | ‖x‖ ≤ (L:ℝ)/4}) (i : Fin 2) :
    Tendsto (fun N => leg s i (approx Δ L N ψ f)) atTop (𝓝 (leg s i f)) := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  obtain ⟨C,hC,hbound⟩ := exists_reading_bound s.moments
    (r := 2*(L:ℝ)) (mul_pos (by norm_num) hL') i
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε/(C+1)
  have hc : 0 < C+1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  have hη : 0 < η := div_pos hε hc
  filter_upwards [approx_supported hψ Δ,approx_uniform hL hn hψ hp hf Δ hη] with N hN he
  let g := approx Δ L N ψ f - f
  have hg : tsupport ⇑g ⊆ closedBall (0 : Point 2) (2*(L:ℝ)) := by
    refine (tsupport_sub ⇑(approx Δ L N ψ f) ⇑f).trans ?_
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    rcases hx with hx|hx
    · exact hN f hx
    · exact (hf hx).trans (by linarith only [hL'])
  have hx : (leg s i (approx Δ L N ψ f) - leg s i f) =ᵐ[(normalizedLaw Q).toMeasure]
      fun ω => ω (componentTest i g) := by
    filter_upwards [Lp.coeFn_sub (leg s i (approx Δ L N ψ f)) (leg s i f),
      leg_ae s i (approx Δ L N ψ f),leg_ae s i f] with ω hw h₁ h₂
    rw [hw]
    change leg s i (approx Δ L N ψ f) ω - leg s i f ω = _
    rw [h₁,h₂]
    exact ((congrArg ω (map_sub (SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single i (1 : ℝ) : SpinSpace 2))) (approx Δ L N ψ f) f)).trans
        (map_sub ω _ _)).symm
  rw [dist_eq_norm]
  refine (hbound hg hx hη.le (fun y => by simpa only [g,sub_apply] using he y)).trans_lt ?_
  exact (mul_lt_mul_of_pos_left (lt_add_one C) hη).trans_eq (div_mul_cancel₀ ε hc.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity
end
