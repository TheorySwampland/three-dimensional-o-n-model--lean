module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Angle.Orbit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation under the radial integral. The norm of the
derivative has a common compactly supported bound for all angles
between minus one and one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space plane plane_add plane_deriv plane_zero plane_mulVec planeFrame
  plane_orthogonal turn turn_state Good state)
variable {ι : Type} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {i j : Fin 3} {n : ℕ} {f : Fin n → RealTest} {a : Block} {A : Table ι}

theorem turnedWeight_integral_deriv (hc : G.IsConformal (fun _ => Δ)) (hf : Valid f)
    (hij : i ≠ j) (l : Fin n → Fin 2) :
    HasDerivAt (fun θ => ∫ z : Config 2 n, turnedWeight i j f θ z • state G Δ l z)
      (∫ z : Config 2 n, angleWeight i j f 0 z • state G Δ l z) 0 := by
  let S := Set.Icc (-1 : ℝ) 1
  let K := orbit i j f
  let F := fun θ z => turnedWeight i j f θ z • state G Δ l z
  let D := fun θ z => angleWeight i j f θ z • state G Δ l z
  have hs : S ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hK : IsCompact K := orbit_compact hf i j
  have hF (θ : ℝ) (hθ : θ ∈ S) : Integrable (F θ) :=
    orbit_integrable hc hf hij l
      ((continuous_turnedWeight i j f).comp (continuous_const.prodMk continuous_id))
      (fun _ => weight_in_orbit hij hθ)
  have hD : Integrable (D 0) :=
    orbit_integrable hc hf hij l
      ((continuous_angleWeight i j f).comp (continuous_const.prodMk continuous_id))
      (fun _ => angle_in_orbit hij (mem_of_mem_nhds hs))
  have hcont : ContinuousOn (fun p : ℝ × Config 2 n => D p.1 p.2) (S ×ˢ K) :=
    (continuous_angleWeight i j f).continuousOn.smul
      ((orbit_continuous hc hf hij l).comp continuous_snd.continuousOn (fun _ hp => hp.2))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hcont
  let bound := K.indicator (fun _ => C)
  have hb : Integrable bound :=
    (integrableOn_const (C := C) (μ := volume) hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := D) (bound := bound) hs
    (Eventually.mono hs fun θ hθ => (hF θ hθ).aestronglyMeasurable)
    (hF 0 (mem_of_mem_nhds hs)) hD.aestronglyMeasurable
    (.of_forall fun z θ hθ => ?_) hb
    (.of_forall fun z θ _ => (turnedWeight_deriv hij f z θ).smul_const _)).2
  by_cases hz : z ∈ K
  · rw [show bound z = C from Set.indicator_of_mem hz _]
    exact hC (θ,z) ⟨hθ,hz⟩
  have hzero : angleWeight i j f θ z = 0 :=
    not_ne_iff.mp (mt (angle_in_orbit hij hθ) hz)
  simp only [D, hzero, zero_smul, norm_zero, bound, Set.indicator_of_notMem hz, le_refl]

theorem angleWeight_integral (hc : G.IsConformal (fun _ => Δ)) (hf : Valid f)
    (i j : Fin 3) (l : Fin n → Fin 2) :
    (∫ z : Config 2 n, angleWeight i j f 0 z • state G Δ l z) =
      ∑ k : Fin n, window G Δ l (angleLeg i j f k) := by
  simp only [angleWeight, turnedWeight, neg_zero, plane_zero, Finset.sum_smul]
  exact integral_finsetSum _ (fun k _ => integrable hc l (hf.angleLeg i j k))

theorem angle_window (hc : G.IsConformal (fun _ => Δ)) (hf : Valid f)
    (hij : i ≠ j) (l : Fin n → Fin 2) :
    HasDerivAt (fun θ => turn G Δ i j θ (window G Δ l f))
      (∑ k : Fin n, window G Δ l (angleLeg i j f k)) 0 := by
  simp_rw [turn_window hc hij l hf]
  rw [← angleWeight_integral hc hf]
  exact turnedWeight_integral_deriv hc hf hij l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
