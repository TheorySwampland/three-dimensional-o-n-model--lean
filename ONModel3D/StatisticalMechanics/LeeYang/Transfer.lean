module

public import ONModel3D.StatisticalMechanics.LeeYang.Component
public import ONModel3D.StatisticalMechanics.LeeYang.Regularize
public import ONModel3D.StatisticalMechanics.LeeYang.Joint

/-! Move hyperbolicity across a compact connected set on which the
polynomial is nonzero, continuity/cone-heat.md, lines 38–47. The
regularized polynomials stay nonzero on the whole set for all sufficiently
small perturbations. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MvPolynomial
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ℕ} {P : MvPolynomial ι ℝ} {e v : ι → ℝ}

private theorem continuous_iterate_shear (hd : 0 < d) {F : ℝ → MvPolynomial ι ℝ}
    (hh : ∀ δ, (F δ).IsHomogeneous d)
    (hc : Continuous (fun p : ℝ × (ι → ℝ) => eval p.2 (F p.1)))
    (e : ι → ℝ) (i j : ι) (n : ℕ) :
    Continuous (fun p : ℝ × (ι → ℝ) => eval p.2 ((shear e i j p.1)^[n] (F p.1))) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    have hdir := continuous_dir (F := fun δ => (shear e i j δ)^[n] (F δ))
      (v := fun _ => e) (fun δ => iterate_shear_homogeneous e i j δ hd (hh δ) n)
      ih continuous_const
    have hsk : Continuous (fun p : ℝ × (ι → ℝ) => eval p.2 (skew e i j)) :=
      (skew e i j).continuous_eval.comp continuous_snd
    simp only [Function.iterate_succ_apply', shear, map_add, map_mul, eval_C]
    exact ih.add ((continuous_fst.mul hsk).mul hdir)

theorem continuous_regularize (hd : 0 < d) (hP : P.IsHomogeneous d)
    (e : ι → ℝ) (i : ι) (l : List ι) :
    Continuous (fun p : ℝ × (ι → ℝ) => eval p.2 (regularize d e i p.1 l P)) := by
  induction l with
  | nil => exact P.continuous_eval.comp continuous_snd
  | cons j l ih =>
    exact continuous_iterate_shear hd (F := fun δ => regularize d e i δ l P)
      (fun δ => regularize_homogeneous e i δ l hd hP) ih e i j d

theorem hyperbolic_move (hd : 0 < d) (hP : P.IsHomogeneous d) (hp : P.HyperbolicAt e)
    {S : Set (ι → ℝ)} (hk : IsCompact S) (hc : IsPreconnected S)
    (hn : ∀ x ∈ S, eval x P ≠ 0) (he : e ∈ S) (hv : v ∈ S) : P.HyperbolicAt v := by
  obtain ⟨i,hi⟩ := nonzero_direction hd hP hp.1
  let l := (Finset.univ : Finset ι).toList
  have hl (j : ι) : j ∈ l := by simp [l]
  let F (δ : ℝ) := regularize d e i δ l P
  have hh (δ : ℝ) : (F δ).IsHomogeneous d := regularize_homogeneous e i δ l hd hP
  have hF : Continuous (fun p : ℝ × (ι → ℝ) => eval p.2 (F p.1)) :=
    continuous_regularize hd hP e i l
  have h0 : F 0 = P := regularize_zero d e i l P
  have hu : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ S, eval x (F δ) ≠ 0 := by
    refine hk.eventually_forall_of_forall_eventually fun x hx => ?_
    exact (hF.tendsto (0,x)).eventually_ne (by dsimp only; rw [h0]; exact hn x hx)
  refine hyperbolic_of_limit (F := F) (v := fun _ => v) (l := 𝓝[>] (0:ℝ))
    (hn v hv) (Eventually.of_forall hh) ?_ ?_
  · filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hδ hpos
    have hs : Strict (F δ) e := strict_regularize hd hP hp hi (show 0 < δ from hpos).ne' hl
    exact (hs.move hd (hh δ) hc hδ he hv).1
  · intro x t
    have ht := (hF.comp (continuous_id.prodMk (continuous_const (y := x + t • v)))).tendsto 0
    simp only [Function.comp_apply, id_eq, h0] at ht
    exact ht.mono_left nhdsWithin_le_nhds

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
