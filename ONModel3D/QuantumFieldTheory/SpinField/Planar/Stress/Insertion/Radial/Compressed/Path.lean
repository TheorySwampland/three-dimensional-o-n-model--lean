module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compressed.Differential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compressed.Form

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial

namespace Compressed

/-! The straight path of nested spheres. The angular condition on the
translation is sufficient to keep every point of a word strictly
outside the moving sphere prior to its inversion. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r s t : ℝ} {u v : Point 2}

def width (s : ℝ) := 1 - s/2

theorem width_pos (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 < width s := by
  unfold width
  linarith only [hs.2]

private theorem shift_lower (hu : radius u ≤ 1/8)
    (hs : s ∈ Set.Icc (0:ℝ) 1) {v : Point 2} (hv : 1 < radius v) :
    width s < radius (v - s • u) := by
  have he (z : Point 2) : radius z = ‖WithLp.toLp 2 z‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  have ht : radius v ≤ radius (v - s • u) + radius (s • u) := by
    simp only [he,WithLp.toLp_sub]
    exact norm_le_norm_sub_add _ _
  rw [radius_smul hs.1] at ht
  unfold width
  linarith only [ht,hv,hs.1,mul_le_mul_of_nonneg_left hu hs.1]

theorem good (hu : radius u ≤ 1/8) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (w : Word) : Good (width s • inverseShift w (s • u)) := by
  have hw := width_pos hs
  have hn (i) : w.outer i - s • u ≠ 0 := by
    intro he
    have ht := hw.trans (shift_lower hu hs (w.outside i))
    rw [he] at ht
    simp [radius] at ht
  refine ⟨?_,fun i => smul_ne_zero hw.ne' (inv_ne (hn i)),?_⟩
  · intro i j e
    exact w.outer_distinct (sub_left_inj.mp (inv_injective
      (smul_right_injective _ hw.ne' e)))
  intro i
  rw [Pi.smul_apply,inverseShift,radius_smul hw.le,inv_radius (hn i),
    ← div_eq_mul_inv,div_lt_one (radius_pos (hn i))]
  exact shift_lower hu hs (w.outside i)

def path (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (u : Point 2)
    (s : ℝ) (w : Word) := act G Δ w (width s,s • u)

theorem path_zero (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (u : Point 2) :
    path G Δ u 0 = vector G Δ := by
  funext w
  simp [path,width]

theorem path_one (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (u : Point 2) :
    path G Δ u 1 = moved G Δ u := by
  funext w
  rw [path,show width 1 = 1/2 by unfold width; norm_num,one_smul,act_half]

theorem path_deriv_zero (hc : G.IsConformal (fun _ => Δ))
    (w : Word) (u : Point 2) :
    HasDerivAt (fun s => path G Δ u s w) (generator G Δ u w) 0 := by
  let f (t : ℝ) := (width t,t • u)
  have hd : HasDerivAt f (-(1/2),u) 0 := by
    have he := ((hasDerivAt_id' (0:ℝ)).div_const 2).const_sub 1
    exact he.prodMk (by simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const u)
  have hp : DifferentiableAt ℝ (act G Δ w) (f 0) := by
    simpa [f,width] using act_differentiable hc w
  have he := hp.hasFDerivAt.comp_hasDerivAt 0 hd
  have hf : f 0 = (1,0) := by simp [f,width]
  rw [hf,act_derivative hc] at he
  exact he

theorem path_deriv (hc : G.IsConformal (fun _ => Δ))
    (hu : radius u ≤ 1/8) (hs : s ∈ Set.Icc (0:ℝ) 1) (w : Word) :
    HasDerivAt (fun t => path G Δ u t w)
      ((width s)⁻¹ • weight Δ w (width s) (s • u) •
        generator G Δ u (atWord (good hu hs w))) s := by
  have hr := width_pos hs
  let offset := fun t : ℝ => (t-s)/width s
  have hd : HasDerivAt offset (width s)⁻¹ s := by
    simpa [offset] using ((hasDerivAt_id' s).sub_const s).div_const (width s)
  have he := (path_deriv_zero hc (atWord (good hu hs w)) u).scomp_of_eq s hd
    (by simp [offset])
  have hv := he.fun_const_smul (weight Δ w (width s) (s • u))
  rw [smul_comm (weight Δ w (width s) (s • u))] at hv
  refine hv.congr_of_eventuallyEq ?_
  have hm : Tendsto (fun t => width (offset t)) (𝓝 s) (𝓝 1) := by
    simpa [width,offset] using
      ((hd.continuousAt.div_const 2).const_sub 1)
  filter_upwards [hm.eventually (Ioi_mem_nhds one_pos)] with t ht
  have ht' : 0 < width (offset t) := ht
  dsimp only [Function.comp_apply,path]
  rw [act_mul G Δ hr (good hu hs w) ht']
  have h₁ : width s * width (offset t) = width t := by
    have ha : width s * offset t = t-s := mul_div_cancel₀ _ hr.ne'
    rw [show width (offset t) = 1-offset t/2 from rfl,mul_sub,mul_one,
      ← mul_div_assoc,ha]
    unfold width
    ring
  have h₂ : s • u + width s • offset t • u = t • u := by
    rw [smul_smul,← add_smul,show offset t = (t-s)/width s from rfl,
      mul_div_cancel₀ _ hr.ne',add_sub_cancel]
  rw [h₁,h₂]

end Compressed

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
