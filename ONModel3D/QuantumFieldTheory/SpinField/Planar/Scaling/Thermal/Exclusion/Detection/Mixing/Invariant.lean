module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Average

/-! If a lattice wave represents a physical vector invariant under
the quarter turn, averaging the insertion preserves the same wave
in the scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Wall (Observable)
open Positive.Cross (Space wave)

variable {ι : Type*} {l : Filter ι} {X : ι → Observable} {p : ι → ℕ} {u v : ι → Space}

theorem spin_near (h : Tendsto (fun i => dist (u i) (v i)) l (𝓝 0))
    (hv : Tendsto (fun i => dist (spin (v i)) (v i)) l (𝓝 0)) :
    Tendsto (fun i => dist (spin (u i)) (v i)) l (𝓝 0) := by
  have ht := h.add hv
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  simpa only [spin.isometry.dist_eq] using dist_triangle (spin (u i)) (spin (v i)) (v i)

private theorem add_near {w z : ι → Space}
    (h : Tendsto (fun i => dist (u i) (v i)) l (𝓝 0))
    (h' : Tendsto (fun i => dist (w i) (z i)) l (𝓝 0)) :
    Tendsto (fun i => dist (u i+w i) (v i+z i)) l (𝓝 0) := by
  have ht := h.add h'
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,add_sub_add_comm]
  exact norm_add_le ..

private theorem fixed (z : Space) : (1/4:ℝ) • (z+z+z+z) = z := by
  have h : ((1+1+1+1:ℝ) • z) = z+z+z+z := by simp only [add_smul,one_smul]
  rw [← h,smul_smul]
  norm_num

theorem average_near (hx : Tendsto (fun i => dist (wave (p i) (X i)) (v i)) l (𝓝 0))
    (hv : Tendsto (fun i => dist (spin (v i)) (v i)) l (𝓝 0)) :
    Tendsto (fun i => dist (wave (p i) (average (X i))) (v i)) l (𝓝 0) := by
  have h₁ := spin_near hx hv
  have h₂ := spin_near h₁ hv
  have h₃ := spin_near h₂ hv
  have ht := (add_near (add_near (add_near hx h₁) h₂) h₃).const_mul ‖(1/4:ℝ)‖
  rw [mul_zero] at ht
  refine ht.congr fun i => ?_
  rw [wave_average,dist_eq_norm,← norm_smul]
  rw [smul_sub,fixed,dist_eq_norm]

theorem average_dist (hx : Tendsto (fun i => dist (wave (p i) (X i)) (v i)) l (𝓝 0))
    (hv : Tendsto (fun i => dist (spin (v i)) (v i)) l (𝓝 0)) :
    Tendsto (fun i => dist (wave (p i) (average (X i))) (wave (p i) (X i))) l (𝓝 0) := by
  have ht := (average_near hx hv).add hx
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [dist_comm (wave (p i) (X i))]
  exact dist_triangle ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
