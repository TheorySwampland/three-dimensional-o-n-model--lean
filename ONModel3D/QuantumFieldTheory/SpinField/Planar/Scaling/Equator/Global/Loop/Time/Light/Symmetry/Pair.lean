module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Condition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Definition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Strong vacuum convergence from the second separated square -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Set Filter
open Lower.Contact (openSquare openSquare_open)
open Edge (weak weak_inner)
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {V : Ultrafilter ι} {ξ : ι → H} {u : ι → Motion H}

/-- Uniformly bounded local representatives of the transported vacuum tests. -/
def Models (V : Ultrafilter ι) (ξ : ι → H) (u : ι → Motion H)
    (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ s : Test M, ∃ X : ι → H →L[ℂ] H,
    (∀ i, X i ∈ M s.window) ∧ (∃ K, ∀ i, ‖X i‖ ≤ K) ∧ Tracks V ξ u s.op X

variable {A : H →L[ℂ] H} {X : ι → H →L[ℂ] H} {K : ℝ}

omit [CompleteSpace H] in
private theorem norm_le {x : H} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖⟪x,x⟫_ℂ‖ ≤ c * ‖x‖) : ‖x‖ ≤ c := by
  by_cases hx : x = 0
  · simpa only [hx,norm_zero] using hc
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),pow_two] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hx)

private theorem upper (c : Condition Ω M V ξ) (h : Ambient Ω M)
    (ha : Local M A) (hX : Rows M X) (hb : ∀ i, ‖X i‖ ≤ K)
    (hx : Tracks V ξ u A X) : ‖weak V X hb Ω‖ ≤ ‖A Ω‖ := by
  have hn := norm_of_self_inner (hx.inner hx c h ha ha hX hX)
  let y := weak V X hb Ω
  have hw := (weak_inner V X hb y Ω).norm
  apply norm_le (norm_nonneg _)
  refine le_of_tendsto_of_tendsto hw (hn.mul_const ‖y‖) (.of_forall fun i => ?_)
  exact (norm_inner_le_norm y (X i Ω)).trans_eq (mul_comm _ _)

/-- A second, remote square tests the possible loss of norm in a weak
limit. Its vacuum orbit is dense, and the two squares split spatially. -/
theorem Models.norm (hm : Models V ξ u M) (c : Condition Ω M V ξ) (h : Ambient Ω M)
    (s : Test M) (ha : ∀ i, X i ∈ M s.window) (hb : ∀ i, ‖X i‖ ≤ K)
    (hx : Tracks V ξ u s.op X) : ‖weak V X hb Ω‖ = ‖s.op Ω‖ := by
  have hX : Rows M X := ⟨s.window,s.isOpen,s.bounded,ha,K,hb⟩
  refine le_antisymm (upper c h s.localOp hX hb hx) (norm_le (norm_nonneg _) ?_)
  obtain ⟨r,hr,z,hz⟩ := remote_square s.bounded
  obtain ⟨e,he⟩ := h.spatial s.isOpen s.nonempty (openSquare_open 0 r)
    (square_bounded _ _) hr
  let F := openSquare z 1
  let G := {y : H | ‖⟪s.op Ω,y⟫_ℂ‖ ≤ ‖weak V X hb Ω‖ * ‖y‖}
  have hg : IsClosed G := isClosed_le (by fun_prop) (by fun_prop)
  have hc := h.cyclic F (openSquare_open _ _) (square_nonempty _ one_pos)
  refine closure_minimal (t := G) ?_ hg (hc (s.op Ω))
  rintro _ ⟨B,rfl⟩
  let t : Test M := ⟨z,1,2,one_pos,one_lt_two,B.val,B.property⟩
  obtain ⟨Y,ht,⟨L,hL⟩,hy⟩ := hm t
  have hY : Rows M Y := ⟨t.window,t.isOpen,t.bounded,ht,L,hL⟩
  have hd (i) : Y i ∈ (M (openSquare 0 r)).commutant :=
    h.localize (openSquare_open 0 r) hz (ht i)
  have hh := split_inner e he V hb hL ha hd Ω
  have hi := hx.inner hy c h s.localOp t.localOp hX hY
  change ‖⟪s.op Ω,t.op Ω⟫_ℂ‖ ≤ _
  rw [tendsto_nhds_unique hi hh]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (upper c h t.localOp hY hL hy) (norm_nonneg _))

theorem Models.strong (hm : Models V ξ u M) (c : Condition Ω M V ξ) (h : Ambient Ω M)
    (s : Test M) (ha : ∀ i, X i ∈ M s.window) (hb : ∀ i, ‖X i‖ ≤ K)
    (hx : Tracks V ξ u s.op X) :
    Tendsto (fun i => X i Ω) V (𝓝 (weak V X hb Ω)) := by
  let y := weak V X hb Ω
  have hn : ‖y‖ = ‖s.op Ω‖ := hm.norm c h s ha hb hx
  have hX : Rows M X := ⟨s.window,s.isOpen,s.bounded,ha,K,hb⟩
  have h₁ := norm_of_self_inner (hx.inner hx c h s.localOp s.localOp hX hX)
  have h₂ : Tendsto (fun i => RCLike.re ⟪y,X i Ω⟫_ℂ) V (𝓝 (‖y‖^2)) := by
    have hl := (Complex.continuous_re.tendsto _).comp (weak_inner V X hb y Ω)
    simpa only [Function.comp_def,← RCLike.re_eq_complex_re, y, inner_self_eq_norm_sq] using hl
  have h₃ : Tendsto (fun i => ‖y-X i Ω‖^2) V (𝓝 0) := by
    have ht := ((h₂.const_mul 2).const_sub (‖y‖^2)).add (h₁.pow 2)
    rw [← hn,show ‖y‖^2 - 2*‖y‖^2+‖y‖^2 = 0 by ring] at ht
    exact ht.congr fun i => (norm_sub_sq (𝕜 := ℂ) _ _).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,norm_sub_rev] using h₃.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
