module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.CenterDerivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Traction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A fixed compact shell defines the translation charge as a vector in
the radial magnetic Hilbert space. Its pairing with any test vector
is the ordinary scalar integral over that shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial Stress.Geometry

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {u : Point 2}

/-- This fixed radius is used only to define the vector representative. -/
def mask := gate 4 0

def normal (a : Fin 3) (u : Point 2) : ℝ := fderiv ℝ mask u (axis a)

def transition : Set (Point 2) := tsupport (fderiv ℝ mask)

theorem mask_smooth : ContDiff ℝ ∞ mask := gate_smooth _ _

theorem transition_compact : IsCompact transition :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    ((gate_derivative_support 4 0).trans Set.sdiff_subset)

theorem transition_inside (hu : u ∈ transition) : u ≠ 0 ∧ radius u < 1 := by
  obtain ⟨hb, hn⟩ := gate_derivative_support 4 0 hu
  have hv : ‖u‖ ≤ 1/8 := by
    simpa only [Metric.mem_closedBall, dist_zero_right,
      show 2 * width 4 = 1/8 by norm_num [width]] using hb
  have hd (i : Fin 3) : u i ^ 2 ≤ (1/8:ℝ)^2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm u i).trans hv) _
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i
  refine ⟨hn, ?_⟩
  rw [radius, Real.sqrt_lt' one_pos]
  exact h.trans_lt (by norm_num)

theorem normal_support (a : Fin 3) : tsupport (normal a) ⊆ transition :=
  tsupport_comp_subset (g := fun D : Point 2 →L[ℝ] ℝ => D (axis a)) rfl _

theorem normal_smooth (a : Fin 3) : ContDiff ℝ ∞ (normal a) :=
  (mask_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem normal_compact (a : Fin 3) : HasCompactSupport (normal a) :=
  transition_compact.of_isClosed_subset (isClosed_tsupport _) (normal_support a)

def shellState (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (a b : Fin 3) (u : Point 2) : Space G Δ :=
  normal a u • jointState hg i (Matrix.single a b 1) u

theorem shellState_integrable (hg : G.IsConformal (fun _ => Δ))
    (i : Fin 2) (a b : Fin 3) : Integrable (shellState hg i a b) := by
  have hc : HasCompactSupport (shellState hg i a b) := (normal_compact a).smul_right
  refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport ?_) hc
  intro z hz
  have ht : z ∈ transition := normal_support a (tsupport_smul_subset_left
    (normal a) (jointState hg i (Matrix.single a b 1)) hz)
  exact (normal_smooth a).continuous.continuousAt.smul
    (jointState_continuous hg i _ (transition_inside ht).1 (transition_inside ht).2)

def chargeState (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (b : Fin 3) : Space G Δ :=
  -(∫ u, ∑ a, shellState hg i a b u)

def residualState (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (b : Fin 3) : Space G Δ :=
  chargeState hg i b - magneticGradient hg i b

theorem chargeState_inner (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (b : Fin 3) (v : Space G Δ) :
    ⟪chargeState hg i b, v⟫_ℝ =
      -(∫ u, ∑ a, normal a u * ⟪jointState hg i (Matrix.single a b 1) u, v⟫_ℝ) := by
  have hi := integrable_finsetSum Finset.univ fun a _ => shellState_integrable hg i a b
  rw [chargeState, inner_neg_left, real_inner_comm, ← innerSL_apply_apply ℝ,
    ← ContinuousLinearMap.integral_comp_comm _ hi]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun z => ?_))
  simp only [innerSL_apply_apply, inner_sum, shellState, real_inner_smul_right]
  exact Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm]

theorem jointState_derivative (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (A : Tensor) (hu : u ∈ transition) (l : Fin n → Fin 2) (hx : Good x)
    (v : Config 2 n) :
    ⟪jointState hg i A u, fderiv ℝ (state G Δ l) x v⟫_ℝ =
      fderiv ℝ (correlator G Δ i l A u) x v := by
  have he : correlator G Δ i l A u =ᶠ[𝓝 x]
      (fun z => ⟪jointState hg i A u, state G Δ l z⟫_ℝ) := by
    filter_upwards [hx.eventually] with z hz
    exact (jointState_inner hg i l A (transition_inside hu).1 (transition_inside hu).2 hz).symm
  have hd := (hasFDerivAt_const (jointState hg i A u) x).inner ℝ (state_deriv hg l hx)
  rw [he.fderiv_eq, hd.fderiv]
  simp [fderivInnerCLM_apply]

theorem magneticGradient_derivative (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (b : Fin 3) (l : Fin n → Fin 2) (hx : Good x) (v : Config 2 n) :
    ⟪magneticGradient hg i b, fderiv ℝ (state G Δ l) x v⟫_ℝ =
      fderiv ℝ (fun z => fderiv ℝ (fun w => magnet G Δ i l w z) 0 (axis b)) x v := by
  have he : (fun z => fderiv ℝ (fun w => magnet G Δ i l w z) 0 (axis b)) =ᶠ[𝓝 x]
      (fun z => ⟪magneticGradient hg i b, state G Δ l z⟫_ℝ) := by
    filter_upwards [hx.eventually] with z hz
    exact (magneticGradient_inner hg i l b hz).symm
  have hd := (hasFDerivAt_const (magneticGradient hg i b) x).inner ℝ (state_deriv hg l hx)
  rw [he.fderiv_eq, hd.fderiv]
  simp [fderivInnerCLM_apply]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
