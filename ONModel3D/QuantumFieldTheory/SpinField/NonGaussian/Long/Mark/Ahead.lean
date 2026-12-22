module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Cone

/-! On a sufficiently separated shell a visit near a cone mark violates the height test. Therefore the full neighborhood is untouched when the old endpoint box is first entered. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}
variable {c : ℝ}

theorem Valid.linear_error (hp : p.Valid) (hj : j ≤ p.k)
    (hd : 3100*p.drift ≤ c/16) (hb : p.near j b)
    (hz : Inside p.origin (8*p.size 0) (point z)) (ω : Table) :
    |p.level j ω (point z) - p.level j ω (point b) - p.gradient ω (point z-point b)| ≤
      c/16 * ‖p.gradient ω‖ * ‖point z-point b‖ := by
  let F := p.level j ω
  let D := p.gradient ω
  have hf : Differentiable ℝ F := (hp.variation hj ω).diff
  have he : ‖point z-p.origin‖ ≤ 16*p.size 0 := hz.norm_sub.trans_eq (by ring)
  have hh := (convex_closedBall p.origin (31*p.size 0)).norm_image_sub_le_of_norm_fderiv_le
    (f := F - ⇑D) (C := c/16 * ‖D‖)
    (fun u _ => (hf u).sub D.differentiableAt)
    (by
      intro u hu
      rw [fderiv_sub (hf u) D.differentiableAt,D.fderiv]
      exact (hp.control hj ω (by rwa [Metric.mem_closedBall,dist_eq_norm] at hu)).trans
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
    (x := point b) (y := point z)
    (by rw [Metric.mem_closedBall,dist_eq_norm]; linarith only [hb.bound,p.size_pos 0])
    (by rw [Metric.mem_closedBall,dist_eq_norm]; linarith only [he,p.size_pos 0])
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,← map_sub] at hh
  exact hh

theorem cone.forbidden (hp : p.Valid) (he : p.cone c t ω b y)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 3100*p.drift ≤ c/16) (hj : j ≤ p.k)
    (hgap : 120*p.size j ≤ c*p.size t) (hb : p.near j b)
    (hz : 16*dist z y ≤ c*p.size t) : ¬p.safe j ω b z := by
  have hi := he.inside hc' hz hb
  obtain ⟨_,_,h₁,h₂⟩ := he.margin hc' hz
  have ha := hp.linear_error hj hd hb hi ω
  have hg := hp.gradient_pos ω
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ c/16 * ‖p.gradient ω‖ by positivity)
  intro hs
  linarith only [h₂,h₃,(abs_le.mp ha).1,hs hi,mul_le_mul_of_nonneg_right hgap hg.le,
    mul_nonneg (mul_pos hc (p.size_pos t)).le hg.le]

theorem Valid.gap (hp : p.Valid) (hj : j ≤ p.k) (ht : t ≤ j)
    (h : 120 ≤ c * (2:ℝ)^(j-t)) : 120*p.size j ≤ c*p.size t := by
  rw [ratio ht (hj.trans hp.le),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (p.size_pos _).le

theorem fine_of_gap (p : Layer) {n : ℕ} (h : 100*(p.K+6) ≤ (2:ℝ)^n)
    (hn : n ≤ j) : p.fine j := by
  exact h.trans (dyadic_le hn)

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
