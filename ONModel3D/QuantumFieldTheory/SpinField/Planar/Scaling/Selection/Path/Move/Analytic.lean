module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! An analytic formula evaluated on the raw table moves with that
table. Its Taylor polynomial is taken at the moving constant term.
No analytic radius is imposed on the input arrays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : E → F} {U : FormalMultilinearSeries ℝ E F} {c : E}

theorem jet_limit (hp : BoundedCoeff l p) (hc : Tendsto (fun i => origin (p i)) l (𝓝 c))
    (hx : Tendsto x l (𝓝 0)) (m : ℕ) : Tendsto (jet p m x) l (𝓝 c) := by
  have hz := (centered_jet hp hx m).trans_tendsto (by simpa using hx.norm :
    Tendsto (fun i => ‖x i‖) l (𝓝 0))
  have hh := hc.add hz
  rw [add_zero] at hh
  exact hh.congr fun i => (partialSum_split _ _ _).symm

theorem Agree.analytic {f g : ℕ → ι → E} (h : Agree l a f g) (hW : AnalyticAt ℝ W c)
    (hf : ∀ᶠ m in atTop, Tendsto (f m) l (𝓝 c))
    (hg : ∀ᶠ m in atTop, Tendsto (g m) l (𝓝 c)) :
    Agree l a (fun m i => W (f m i)) (fun m i => W (g m i)) := by
  intro N
  filter_upwards [h N, hf, hg] with m hm hi hj
  exact (hW.hasStrictFDerivAt.isBigO_sub.comp_tendsto (hi.prodMk_nhds hj)).trans hm

theorem values_field [CompleteSpace F]
    (hW : HasFPowerSeriesAt W U c) (hp : BoundedCoeff l p)
    (hc : Tendsto (fun i => origin (p i)) l (𝓝 c)) (ha : Tendsto a l (𝓝 0))
    {y : ℕ → ι → X} (hy : ∀ᶠ m in atTop, y m =O[l] a) :
    Agree l a (values (fun i => substitute U c (p i)) y)
      (fun m i => W (values p y m i)) := by
  intro N
  filter_upwards [hy, eventually_ge_atTop N] with m hm hn
  have hv := hm.trans_tendsto ha
  have hl := jet_limit hp hc hv
  have hs := (hW.hasStrictFDerivAt.isBigO_sub.comp_tendsto
    ((hl (m+1)).prodMk_nhds (hl m))).trans (hp.tail hv (Nat.le_succ m))
  obtain ⟨_, h'⟩ := hW
  have he := field_error h' hp hc hv m
  refine ((hs.sub he).trans (power hm ha (Nat.le_succ_of_le hn))).congr_left fun i => ?_
  exact sub_sub_sub_cancel_left _ _ _

theorem Translates.analytic [CompleteSpace F] (h : Translates l a x p q)
    (hW : HasFPowerSeriesAt W U c) (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hc : Tendsto (fun i => Path.origin (p i)) l (𝓝 c))
    (hc' : Tendsto (fun i => Path.origin (q i)) l (𝓝 c))
    (ha : PositiveScale l a) (hx : x =O[l] a) :
    Translates l a x (fun i => substitute U c (p i)) (fun i => substitute U c (q i)) := by
  obtain ⟨_, h'⟩ := hW
  have hx' := hx.trans_tendsto ha.zero
  refine Translates.of_evaluation (bounded_substitute h' hp hc)
    (bounded_substitute h' hq hc') ha hx' ?_
  intro y hy
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  let Y := fun _ : ℕ => y
  let Z := (fun _ : ℕ => x ∘ (Prod.fst : ι × X → ι)) + Y
  have hY : ∀ᶠ m in atTop, Y m =O[l ×ˢ ⊤] (a ∘ Prod.fst) :=
    Eventually.of_forall fun _ => hy
  have hZ : ∀ᶠ m in atTop, Z m =O[l ×ˢ ⊤] (a ∘ Prod.fst) :=
    Eventually.of_forall fun _ => (hx.comp_tendsto ht).add hy
  have hp' := bounded_reindex hp ht
  have hq' := bounded_reindex hq ht
  have huv := ha.zero.comp ht
  have h₁ := values_field h'.hasFPowerSeriesAt hq' (hc'.comp ht) huv hY
  have h₂ := values_field h'.hasFPowerSeriesAt hp' (hc.comp ht) huv hZ
  have he := (h.values_at hp hq ha.zero hx' ht hY).analytic h'.hasFPowerSeriesAt.analyticAt
    (hY.mono fun m hm => jet_limit hq' (hc'.comp ht) (hm.trans_tendsto huv) m)
    (hZ.mono fun m hm => jet_limit hp' (hc.comp ht) (hm.trans_tendsto huv) m)
  exact (h₁.trans he).trans h₂.symm

variable {A B : Family ι X (E →L[ℝ] F)} {G H : Family ι X (X →L[ℝ] E)}

theorem Agree.compose {f g : ℕ → ι → E →L[ℝ] F} {r s : ℕ → ι → X →L[ℝ] E}
    (h : Agree l a f g) (h' : Agree l a r s)
    (hg : ∀ᶠ m in atTop, g m =O[l] fun _ => (1:ℝ))
    (hr : ∀ᶠ m in atTop, r m =O[l] fun _ => (1:ℝ)) :
    Agree l a (fun m i => (f m i).comp (r m i)) (fun m i => (g m i).comp (s m i)) := by
  let L : (E →L[ℝ] F) →L[ℝ] (X →L[ℝ] E) →L[ℝ] X →L[ℝ] F :=
    ContinuousLinearMap.compL ℝ X E F
  have hc := h.linear (F := (X →L[ℝ] E) →L[ℝ] X →L[ℝ] F) L
  have hb : ∀ᶠ m in atTop, (fun i => L (g m i)) =O[l] fun _ => (1:ℝ) := by
    filter_upwards [hg] with m hm
    refine (IsBigO.of_norm_le (fun i => ?_)).trans hm.norm_left
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun r => (g m i).opNorm_comp_le r
  exact hc.action h' hb hr

theorem Translates.chain (h : Translates l a x A B) (h' : Translates l a x G H)
    (hA : BoundedCoeff l A) (hB : BoundedCoeff l B)
    (hG : BoundedCoeff l G) (hH : BoundedCoeff l H)
    (ha : PositiveScale l a) (hx : x =O[l] a) :
    Translates l a x (A ⋄ G) (B ⋄ H) := by
  have hx' := hx.trans_tendsto ha.zero
  refine Translates.of_evaluation (chain_bounded hA hG) (chain_bounded hB hH) ha hx' ?_
  intro y hy
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have h₀ := ha.zero.comp ht
  let z := fun _ : ℕ => y
  let r := (fun _ : ℕ => x ∘ (Prod.fst : ι × X → ι)) + z
  have hz : ∀ᶠ m in atTop, z m =O[l ×ˢ ⊤] (a ∘ Prod.fst) := Eventually.of_forall fun _ => hy
  have hr : ∀ᶠ m in atTop, r m =O[l ×ˢ ⊤] (a ∘ Prod.fst) :=
    Eventually.of_forall fun _ => (hx.comp_tendsto ht).add hy
  have h₁ := h.values_at hA hB ha.zero hx' ht hz
  have h₂ := h'.values_at hG hH ha.zero hx' ht hz
  have h₃ := h₁.compose h₂
    (hr.mono fun m hm => (bounded_reindex hA ht).jet_le (hm.trans_tendsto h₀) m)
    (hz.mono fun m hm => (bounded_reindex hH ht).jet_le (hm.trans_tendsto h₀) m)
  exact (values_chain (bounded_reindex hB ht) (bounded_reindex hH ht) h₀ hz).trans
    (h₃.trans (values_chain (bounded_reindex hA ht) (bounded_reindex hG ht) h₀ hr).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
