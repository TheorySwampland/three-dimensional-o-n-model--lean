module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Integral
import Mathlib.Tactic.Positivity

/-! All estimates for the weak primitive hold in a single ball, including
on the zero set of the residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter Metric UniqueCFT.Rigidity
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem weak_primitive_of_contraction [ProperSpace E] (h : Relative G f)
    (hc : LocalContraction (fun x => ‖f x‖)) :
    ∃ (U : E → ℝ) (A D δ r : ℝ), 0 ≤ A ∧ 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < r ∧
      (∃ L, LipschitzOnWith L U (ball (0:E) r)) ∧
      (∀ x ∈ ball (0:E) r, f x = 0 → U x = 0) ∧
      (∀ x ∈ ball (0:E) r, |U x| ≤ D * ‖f x‖ ^ (1+δ)) ∧
      ∀ x ∈ ball (0:E) r, ∀ y ∈ ball (0:E) r,
        |U y - U x - ∫ t in (0:ℝ)..1, paired G f (x + t • (y-x)) (y-x)| ≤
          A * (∫ t in (0:ℝ)..1, ‖x + t • (y-x)‖ * ‖f (x + t • (y-x))‖) * ‖y-x‖ := by
  obtain ⟨S,hS,U,C,D,δ,hU,hD,hδ,hδ',hsize⟩ := primitive_of_contraction h hc
  obtain ⟨K,hK,R,hR,hb⟩ := h.ball
  have hf := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  have hw : ∀ᶠ x in 𝓝 (0:E), ‖paired G f x‖ ≤ K*‖f x‖ :=
    Eventually.mono (closedBall_mem_nhds _ hR) (hb R le_rfl).1
  have hreg := hU.regular hS hf (paired_flat h.field hf h.vanishes) hw
  have ht : ∀ᶠ x in 𝓝 (0:E),
      (x ∈ S ∧ ContinuousAt U x ∧ ContinuousAt (fun z => ‖f z‖) x ∧
        ContinuousAt (paired G f) x) ∧
      (x ∈ S ∧ ‖x‖ ≤ 1 ∧ ‖f x‖ ≤ 1 ∧ ‖paired G f x‖ ≤ K) ∧
      |U x| ≤ D * ‖f x‖ ^ (1+δ) := by
    have hd : ∀ᶠ x in 𝓝 (0:E), ‖f x‖ ≤ 1 :=
      hf.continuousAt.norm.eventually (ge_mem_nhds (by simp [h.vanishes]))
    filter_upwards [hS,hsize,hreg,hw,hd,closedBall_mem_nhds (0:E) zero_lt_one,
      h.field.eventually (by simp),h.regular.eventually (by simp)]
      with x hx hs hu hω hd' hx' hG hf'
    exact ⟨⟨hx,hu.1,hf'.continuousAt.norm,(hG.clm_apply hf').continuousAt⟩,
      ⟨hx,by simpa only [dist_zero_right] using mem_closedBall.mp hx',hd',
        hω.trans (mul_le_of_le_one_right hK hd')⟩,hs⟩
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp ht
  have hC := hU.nonneg
  refine ⟨U,4*C,D,δ,r,by positivity,hD,hδ,hδ',hr,?_,?_,fun x hx => (hball x hx).2.2,?_⟩
  · refine ⟨⟨K+C*(2*1)*(2*1),by positivity⟩,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
    intro y hy x hx
    rw [Real.dist_eq,dist_eq_norm]
    have hl := hU.chord (x := x) (y := y) (L := 0) (R := 1) (V := 1) (M := K)
      zero_le_one (fun t ht => by
        obtain ⟨hm,hr,hv,hk⟩ := (hball _ ((convex_ball _ _).add_smul_sub_mem hx hy ht)).2.1
        exact ⟨hm,hr,hv,by simpa only [sub_zero] using hk⟩)
    rw [zero_apply,sub_zero] at hl
    exact hl
  · intro x hx hz
    exact hU.vanishes x (hball x hx).1.1 (by simp [hz])
  · intro x hx y hy
    exact integral_of_primitive hU fun t ht =>
      (hball _ ((convex_ball _ _).add_smul_sub_mem hx hy ht)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
