module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Polarization

/-! Differentiation of the central magnetic state and continuity of the
nearby stress insertion, both in the same radial Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial Stress.Geometry
open Plane (Inside localState chartLabels chartScale positiveState)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {u : Point 2}

theorem local_chart_smooth (hu : radius u < 1) : ContDiffAt ℝ ∞ chart u := by
  have hs : ContDiffAt ℝ ∞ inversion (u+axisTime) := UniqueCFT.Kelvin.inv_smooth (shift_ne hu.ne)
  exact (hs.comp u (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const

private theorem single_formula (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2) (u : Point 2) :
    magneticState hg i u = Plane.project hg
      ((radius (u+axisTime) ^ (2*Δ))⁻¹ • positiveState G Δ ![.inl i] ![chart u]) := by
  have hl : chartLabels ![.inl i] ![u] = ![.inl i] := by
    funext k
    fin_cases k
    rfl
  have hs : chartScale Δ ![.inl i] ![u] = radius (u+axisTime) ^ (2*Δ) := by
    simp [chartScale, ScalarStressKernel.dimension]
  have hx : chart ∘ ![u] = ![chart u] := by funext k; fin_cases k; rfl
  rw [magneticState, localState, hl, hs, hx]

theorem magneticState_smooth (hg : G.IsConformal (fun _ => Δ))
    (i : Fin 2) (hu : radius u < 1) : ContDiffAt ℝ ∞ (magneticState hg i) u := by
  have hp := shift_ne hu.ne
  have hs : ContDiffAt ℝ ∞ (fun v => radius (v+axisTime) ^ (2*Δ)) u :=
    ((Insertion.Radial.radius_smooth hp).comp (f := fun v => v + axisTime) u
      (contDiffAt_id.add contDiffAt_const)).rpow_const_of_ne
      (radius_pos hp).ne'
  have hc : ContDiffAt ℝ ∞ (fun v => ![chart v]) u := by
    refine contDiffAt_pi.mpr fun k => ?_
    fin_cases k
    exact local_chart_smooth hu
  have hv : Plane.Positive ![chart u] := by
    refine ⟨Function.injective_of_subsingleton _, fun j => ?_⟩
    fin_cases j
    exact chart_positive hu
  rw [funext (single_formula hg i)]
  exact (Plane.project hg).contDiff.contDiffAt.comp u
    ((hs.inv (Real.rpow_pos_of_pos (radius_pos hp) _).ne').smul
      ((Plane.positiveState_smooth hg ![.inl i] hv).comp (f := fun v => ![chart v]) u hc))

def magneticGradient (hg : G.IsConformal (fun _ => Δ))
    (i : Fin 2) (b : Fin 3) : Space G Δ :=
  fderiv ℝ (magneticState hg i) 0 (axis b)

theorem magneticGradient_inner (hg : G.IsConformal (fun _ => Δ))
    (i : Fin 2) (l : Fin n → Fin 2) (b : Fin 3) (hx : Good x) :
    ⟪magneticGradient hg i b, state G Δ l x⟫_ℝ =
      fderiv ℝ (fun z => magnet G Δ i l z x) 0 (axis b) := by
  have hr : radius (0 : Point 2) < 1 := by simp [radius]
  have hm := (magneticState_smooth hg i hr).differentiableAt (by simp)
  have he : (fun z => magnet G Δ i l z x) =ᶠ[𝓝 (0 : Point 2)]
      fun z => ⟪magneticState hg i z, state G Δ l x⟫_ℝ := by
    filter_upwards [continuous_radius.continuousAt.eventually_lt_const hr] with z hz
    exact (magneticState_inner hg i l hz hx).symm
  have hd := hm.hasFDerivAt.inner ℝ (hasFDerivAt_const (state G Δ l x) (0 : Point 2))
  rw [he.fderiv_eq, hd.fderiv]
  simp [magneticGradient, fderivInnerCLM_apply]

private def turned (A : Tensor) (u : Point 2) : Tensor :=
  let R := QFTInfra.CFT.reflection (u+axisTime)
  R * A * R.transpose

private theorem turned_continuous (A : Tensor) (hu : radius u < 1) :
    ContinuousAt (turned A) u := by
  have hv : Continuous (fun z : Point 2 => z + axisTime) := by fun_prop
  have hR : ContinuousAt (fun z : Point 2 => QFTInfra.CFT.reflection (z+axisTime)) u := by
    have hn := (radius_pos (shift_ne hu.ne)).ne'
    have hD : ContinuousAt (fun z : Point 2 => 2 / radius (z+axisTime)^2) u :=
      continuousAt_const.div ((continuous_radius.comp hv).continuousAt.pow 2)
        (pow_ne_zero 2 hn)
    exact continuousAt_const.sub (hD.smul (hv.matrix_vecMulVec hv).continuousAt)
  have ht : Continuous (fun M : Tensor => M.transpose) := continuous_id.matrix_transpose
  exact (hR.mul continuousAt_const).mul (ht.continuousAt.comp hR)

private theorem joint_formula (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (A : Tensor) (u : Point 2) :
    jointState hg i A u = Plane.project hg
      ((radius (u + axisTime) ^ (2 * ((2:ℝ)+1)))⁻¹ •
        positiveState G Δ ![.inr (turned A u), .inl i] ![chart u, chart 0]) := by
  have hl : chartLabels ![.inr A, .inl i] ![u, 0] = ![.inr (turned A u), .inl i] := by
    funext k
    fin_cases k <;> rfl
  have hs : chartScale Δ ![.inr A, .inl i] ![u, 0] = radius (u+axisTime) ^ (2 * ((2:ℝ)+1)) := by
    simp [chartScale, ScalarStressKernel.dimension, Fin.prod_univ_two, radius_axisTime]
  have hx : chart ∘ ![u, (0:Point 2)] = ![chart u, chart 0] := by
    funext k
    fin_cases k <;> rfl
  rw [jointState, localState, hl, hs, hx]

theorem jointState_continuous (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (A : Tensor) (hu : u ≠ 0) (hr : radius u < 1) :
    ContinuousAt (jointState hg i A) u := by
  let p := fun z : Point 2 => (![chart z, chart 0] : Config 2 2)
  have hc : ContinuousAt p u := by
    refine continuousAt_pi.mpr fun j => ?_
    fin_cases j
    · exact (local_chart_smooth hr).continuousAt
    · exact continuousAt_const
  have hp : Plane.Positive (p u) := by
    have he : p u = chart ∘ ![u, 0] := by funext j; fin_cases j <;> rfl
    rw [he]
    exact (double_inside hu hr).positive
  have hV : ContinuousAt (fun z => positiveState G Δ ![.inr (turned A z), .inl i] (p z)) u := by
    let U := fun z : Point 2 => ∑ a, ∑ b, turned A z a b •
      positiveState G Δ ![.inr (Matrix.single a b 1), .inl i] (p z)
    have hU : ContinuousAt U u := by
      unfold ContinuousAt U
      refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
      have ha : ContinuousAt (fun z => turned A z a b) u :=
        (show Continuous (fun M : Tensor => M a b) by fun_prop).continuousAt.comp
          (turned_continuous A hr)
      exact ha.smul ((Plane.positiveState_smooth hg _ hp).continuousAt.comp hc)
    refine hU.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually hp.eventually] with z hz
    exact Plane.pair_expansion hg hz i _
  have hr' : ContinuousAt (fun z : Point 2 => radius (z+axisTime)) u :=
    continuous_radius.continuousAt.comp (by fun_prop)
  have hp' := radius_pos (shift_ne hr.ne)
  have hpow : ContinuousAt (fun z : Point 2 => (radius (z+axisTime) ^ (2*((2:ℝ)+1)))⁻¹) u :=
    (hr'.rpow_const (.inl hp'.ne')).inv₀ (Real.rpow_pos_of_pos hp' _).ne'
  rw [funext (joint_formula hg i A)]
  exact (Plane.project hg).continuous.continuousAt.comp (hpow.smul hV)

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
