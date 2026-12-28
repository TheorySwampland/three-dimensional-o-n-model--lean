module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Integral
public import UniqueCFT.Analysis.Rigidity.Chain.WeakCenter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniformly small chord error also suffices on the analytic chart.
The passage to the zero set comes from the analytic gradient estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter Metric Set UniqueCFT.Rigidity
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v U : E → ℝ} {ω : Form E} {C : ℝ}

theorem integral_of_weak_primitive (h : WeakPrimitive S v ω U C) {x y : E}
    (hb : ∀ t ∈ Icc (0:ℝ) 1, let z := x + t • (y-x)
      z ∈ S ∧ ContinuousAt U z ∧ ContinuousAt v z ∧ ContinuousAt ω z) :
    |U y - U x - ∫ t in (0:ℝ)..1, ω (x + t • (y-x)) (y-x)| ≤
      2*C * (∫ t in (0:ℝ)..1, v (x + t • (y-x))) * ‖y-x‖ := by
  have he : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ δ →
      |U y-U x-edge ω x y| ≤ C/2*(1+1)*(v x+v y+ε)*‖y-x‖ := by
    rw [show C/2*(1+1) = C by ring]
    exact h.close
  simpa only [one_mul,show 4*(C/2) = 2*C by ring] using
    integral_of_chord_control (w := fun _ => 1) (C := C/2) he continuous_const hb

variable [FiniteDimensional ℝ E] {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem primitive_of_weak_local (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hw : Chain.WeakLocal f (paired G f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : E → ℝ) (C D δ r : ℝ), 2*C ≤ ε ∧ 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < r ∧
      WeakPrimitive (ball (0:E) r) (fun x => ‖f x‖) (paired G f) U C ∧
      (∃ L, LipschitzOnWith L U (ball (0:E) r)) ∧
      (∀ x ∈ ball (0:E) r, |U x| ≤ D * ‖f x‖ ^ (1+δ)) ∧
      ∀ x ∈ ball (0:E) r, ∀ y ∈ ball (0:E) r,
        |U y - U x - ∫ t in (0:ℝ)..1, paired G f (x + t • (y-x)) (y-x)| ≤
          2*C * (∫ t in (0:ℝ)..1, ‖f (x + t • (y-x))‖) * ‖y-x‖ := by
  obtain ⟨K,hK,R,hR,hb⟩ := h.ball
  obtain ⟨S,hS,U,C,hC,hU⟩ := hw _ (half_pos hε)
  let T := S ∩ {x | ‖paired G f x‖ ≤ K * ‖f x‖}
  have ht : T ∈ 𝓝 (0:E) :=
    inter_mem hS (Eventually.mono (closedBall_mem_nhds _ hR) (hb R le_rfl).1)
  obtain ⟨B,hB,δ,hδ,hpass⟩ := Passage.of_analytic hf h.vanishes ht
  have hu := hU.mono (show T ⊆ S from inter_subset_left)
  have hω : ∀ x ∈ T, ‖paired G f x‖ ≤ K * ‖f x‖ := fun _ hx => hx.2
  let D := (K*B+C*(2*B+1))*B
  have hn := hu.nonneg
  have hD : 0 ≤ D := by unfold D; positivity
  have hsize : ∀ᶠ x in 𝓝 (0:E), |U x| ≤ D * ‖f x‖ ^ (1+δ) := by
    filter_upwards [hpass,ht] with x hx hxt
    rcases (norm_nonneg (f x)).eq_or_lt with hz | hz
    · rw [hu.vanishes x hxt hz.symm, abs_zero]
      positivity
    obtain ⟨p,h₀,h₁,hm,hv⟩ := hx
    exact hu.along hK hω hB hz h₀ h₁ hm hv
  have hd : ∀ᶠ x in 𝓝 (0:E), ‖f x‖ ≤ 1 :=
    hf.continuousAt.norm.eventually (ge_mem_nhds (by simp [h.vanishes]))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((show ∀ᶠ x in 𝓝 (0:E), x ∈ T from ht).and (hd.and (hsize.and
      ((h.field.eventually (by simp)).and (h.regular.eventually (by simp))))))
  have hsub : ball (0:E) r ⊆ T := fun x hx => (hball x hx).1
  have hL : LipschitzOnWith ⟨K+C*(2*1),by positivity⟩ U (ball (0:E) r) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro y hy x hx
    rw [Real.dist_eq,dist_eq_norm]
    have hl := hu.chord (x := x) (y := y) (L := 0) (V := 1) (M := K)
      zero_le_one (fun t ht => by
        obtain ⟨hm,hv,_⟩ := hball _ ((convex_ball _ _).add_smul_sub_mem hx hy ht)
        exact ⟨hm,hv,by simpa only [sub_zero] using
          (hω _ hm).trans (mul_le_of_le_one_right hK hv)⟩)
    rw [zero_apply,sub_zero] at hl
    exact hl
  refine ⟨U,C,D,δ,r,(le_div_iff₀' zero_lt_two).mp hC,hD,hδ.1,hδ.2,hr,hu.mono hsub,
    ⟨_,hL⟩,fun x hx => (hball x hx).2.2.1,?_⟩
  intro x hx y hy
  apply integral_of_weak_primitive hu
  intro t ht
  have hz := (convex_ball _ _).add_smul_sub_mem hx hy ht
  obtain ⟨hm,_,_,hG,hf'⟩ := hball _ hz
  exact ⟨hm,hL.continuousOn.continuousAt (isOpen_ball.mem_nhds hz),
    hf'.continuousAt.norm,(hG.clm_apply hf').continuousAt⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
