module

public import ONModel3D.StatisticalMechanics.LeeYang.StrictFlow

/-! Remove the perturbations in the time coefficient and in the initial
polynomial, then move to the other directions. Finally move the centre
of the ball to the boundary, continuity/cone-heat.md, lines 51 and 89. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial

variable {ι E : Type*} [Fintype ι] [Fintype E] {d : ℕ} {P Q : MvPolynomial ι ℝ}
    {s : ι} {a b e : ι → ℝ} {v : E → ι → ℝ} {η τ : ℝ}

theorem hyperbolic_evolve_center (hd : 2 ≤ d) (hP : P.IsHomogeneous d) (hp : P.HyperbolicAt b)
    (hb : b s = 0) (hv : ∀ i, v i s = 0) (hn : ∀ x ∈ directions b v, eval x P ≠ 0)
    (hτ : 0 ≤ τ) : (evolve d s b v 0 τ P).HyperbolicAt b := by
  have hd' : 0 < d := by omega
  obtain ⟨i,hi⟩ := nonzero_direction hd' hP hp.1
  let l := (Finset.univ : Finset ι).toList
  have hl (j : ι) : j ∈ l := by simp [l]
  let G (u : ℝ) := regularize d b i u l P
  have hh (u : ℝ) : (G u).IsHomogeneous d := regularize_homogeneous b i u l hd' hP
  have hg : Continuous (fun p : ℝ × (ι → ℝ) => eval p.2 (G p.1)) :=
    continuous_regularize hd' hP b i l
  have h0 : G 0 = P := regularize_zero d b i l P
  have hu : ∀ᶠ u in 𝓝 (0:ℝ), ∀ x ∈ directions b v, eval x (G u) ≠ 0 := by
    refine (isCompact_directions b v).eventually_forall_of_forall_eventually fun x hx => ?_
    exact (hg.tendsto (0,x)).eventually_ne (by dsimp only; rw [h0]; exact hn x hx)
  let H (u : ℝ) := evolve d s b v u τ (G u)
  have hc : Continuous (fun p : ℝ × (ι → ℝ) => eval p.2 (H p.1)) :=
    continuous_evolve s v (F := G) (B := fun _ => b) (U := fun u => u) (T := fun _ => τ)
      hd hh hg continuous_const continuous_id' continuous_const
  have hf : H 0 = evolve d s b v 0 τ P := by simp only [H,h0]
  refine hyperbolic_of_limit (d := d) (l := 𝓝[>] (0:ℝ)) (F := H) (v := fun _ => b)
    ((eval_evolve_of_zero d b v 0 τ P hb).trans_ne hp.1)
    (Eventually.of_forall fun u => evolve_homogeneous s b v u τ hd (hh u)) ?_ ?_
  · filter_upwards [hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u h hpos
    have hp' : 0 < u := hpos
    have hs : Strict (G u) b := strict_regularize hd' hP hp hi hp'.ne' hl
    exact (strict_evolve hd (hh u) hs hb hv h hp' hτ).1
  · intro x t
    have ht := (hc.comp (continuous_id.prodMk (continuous_const (y := x + t • b)))).tendsto 0
    simp only [Function.comp_apply,id_eq,hf] at ht
    exact ht.mono_left nhdsWithin_le_nhds

variable {S : Set (ι → ℝ)}

theorem hyperbolic_evolve_of_subset (hd : 2 ≤ d) (hP : P.IsHomogeneous d)
    (hc : Convex ℝ S) (hz : ∀ x ∈ S, x s = 0) (hp : ∀ x ∈ S, P.HyperbolicAt x)
    (hv : ∀ i, v i s = 0) (hn : directions b v ⊆ S)
    (hτ : 0 ≤ τ) (he : e ∈ S) : (evolve d s b v 0 τ P).HyperbolicAt e := by
  have hb := hn (self_mem_directions b v)
  have ht := hyperbolic_evolve_center hd hP (hp b hb) (hz b hb) hv
    (fun x hx => (hp x (hn hx)).1) hτ
  have hk : IsCompact (segment ℝ b e) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (((continuous_const.sub continuous_id').smul continuous_const).add
      (continuous_id'.smul continuous_const))
  refine hyperbolic_move (by omega) (evolve_homogeneous _ _ _ _ _ hd hP) ht hk
    (convex_segment (𝕜 := ℝ) b e).isPreconnected ?_ (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  intro x hx
  have hx' := hc.segment_subset hb he hx
  exact (eval_evolve_of_zero _ _ _ _ _ _ (hz x hx')).trans_ne (hp x hx').1

theorem hyperbolic_evolve (hd : 2 ≤ d) (hP : P.IsHomogeneous d)
    (hc : Convex ℝ S) (hz : ∀ x ∈ S, x s = 0) (hp : ∀ x ∈ S, P.HyperbolicAt x)
    (hv : ∀ i, v i s = 0) (hτ : 0 ≤ τ) (he : e ∈ S)
    (hn : ∀ u : ℝ, 0 < u → directions (b + u • e) v ⊆ S) :
    (evolve d s b v 0 τ P).HyperbolicAt e := by
  let H (u : ℝ) := evolve d s (b + u • e) v 0 τ P
  have hj : Continuous (fun p : ℝ × (ι → ℝ) => eval p.2 (H p.1)) :=
    continuous_evolve s v (F := fun _ : ℝ => P) (B := fun u => b + u • e)
      (U := fun _ => 0) (T := fun _ => τ) hd (fun _ => hP) (P.continuous_eval.comp continuous_snd)
      (continuous_const.add (continuous_id'.smul continuous_const)) continuous_const continuous_const
  have h0 : H 0 = evolve d s b v 0 τ P := by simp [H]
  refine hyperbolic_of_limit (d := d) (l := 𝓝[>] (0:ℝ)) (F := H) (v := fun _ => e)
    ((eval_evolve_of_zero d b v 0 τ P (hz _ he)).trans_ne (hp e he).1)
    (Eventually.of_forall fun u => evolve_homogeneous s (b + u • e) v 0 τ hd hP) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact hyperbolic_evolve_of_subset hd hP hc hz hp hv (hn u hu) hτ he
  · intro x t
    have ht := (hj.comp (continuous_id.prodMk (continuous_const (y := x + t • e)))).tendsto 0
    simp only [Function.comp_apply,id_eq,h0] at ht
    exact ht.mono_left nhdsWithin_le_nhds

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
