module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Local.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Density
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Event

/-! At time zero the selected test is a function of the configuration. Identify
its posterior moments with the original integrals on all bounded readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K R r L : ℕ} {S : Finset Site} {P : Protocol ↥S K}
  {q Q : ↥S → SpinConfiguration N → ℝ} {ξ : Record K}
  {A δ d : ℝ} {p : ℤ} {ζ f : SpinConfiguration N → ℝ}

theorem Opening.congr {E E' F F' : (SpinConfiguration N → ℝ) → ℝ}
    (h : Opening A L R r p Q E F) (hQ : ∀ x, Ladder.Walk.Tame ν.toMeasure (Q x))
    (he : ∀ G, Ladder.Walk.Tame ν.toMeasure G → E G = E' G)
    (hf : ∀ G, Ladder.Walk.Tame ν.toMeasure G → F G = F' G) :
    Opening A L R r p Q E' F' := by
  intro e t u hu hu'
  let I := band S t u R
  let T := Cap.table A L R p Q E (Cap.slots A R p e I) univ
  have ht (x) : Ladder.Walk.Tame ν.toMeasure (T x) := by
    unfold T Cap.table
    rw [Cap.third_reindex E x]
    exact (Ladder.Walk.Tame.const _).mul (Ladder.Walk.tame_third hQ E _)
  have ht' : T = Cap.table A L R p Q E' (Cap.slots A R p e I) univ := by
    funext x σ
    unfold T Cap.table
    rw [Cap.third_eq hQ he x]
  have hg : gram F T = gram F' T := by
    ext x y
    exact hf _ ((ht x).mul (ht y))
  rw [← ht',← hg]
  exact h e t u hu hu'

theorem initial_dense (hq : Regular q ν.toMeasure) (hi : Integrable f ν.toMeasure)
    {G : SpinConfiguration N → ℝ} (hG : Ladder.Walk.Tame ν.toMeasure G) :
    denseMean P q ν.toMeasure 0 ξ f G = tilted ν.toMeasure f G := by
  rw [denseMean,tilted,P.cond_zero hq,P.cond_zero hq,
    total_const hq _ (hG.integrable hi),total_const hq _ hi]

theorem initial_pass (hq : Regular q ν.toMeasure) (hζ : Start.Event ζ)
    {G : SpinConfiguration N → ℝ} (hG : Ladder.Walk.Tame ν.toMeasure G) :
    passing P q ν.toMeasure 0 ξ (fun _ => ζ) G = ∫ σ, ζ σ * G σ ∂ν.toMeasure := by
  rw [passing,P.cond_zero hq,total_const hq _ (hG.integrable hζ.int)]

theorem initial_density (hq : Regular q ν.toMeasure) (hζ : Start.Event ζ)
    (hf : Start.Allowed ν A R r Q ζ f) (hi : Integrable f ν.toMeasure) :
    Density P q ν.toMeasure 0 ξ (fun _ => ζ) f := by
  refine ⟨hf.1,hf.2.1,?_,?_⟩
  · rw [P.cond_zero hq,total_const hq _ hi]
    exact hf.2.2.1
  intro G hG hn
  have ht : Ladder.Walk.Tame ν.toMeasure G := ⟨hG.1.aestronglyMeasurable,hG.2⟩
  rw [← Protocol.cond_smul]
  refine P.cond_mono hq (fun _ => ht.integrable hi)
    (fun _ => (ht.integrable hζ.int).const_mul _) fun _ σ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf.2.2.2.1 σ) (hn σ)

theorem Stable.initial (h : Stable i j ν P A L R r p 0 0 (fun _ => ζ) ξ)
    (hq : Regular (signal i j S) ν.toMeasure)
    (hQ : ∀ x, Ladder.Walk.Tame ν.toMeasure (scaled i j ν R S x))
    (hζ : Start.Event ζ) (hf : Start.Allowed ν A R r (scaled i j ν R S) ζ f) :
    Opening A L R r p (scaled i j ν R S) (tilted ν.toMeasure f)
      (fun F => ∫ σ, ζ σ * F σ ∂ν.toMeasure) := by
  have hi : Integrable f ν.toMeasure := Integrable.of_bound hf.1.aestronglyMeasurable 1
    (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf.2.1 σ).1]
      exact (hf.2.1 σ).2)
  have he (G) (hG : Ladder.Walk.Tame ν.toMeasure G) :=
    initial_dense (P := P) (ξ := ξ) hq hi hG
  have hd := initial_density (P := P) (ξ := ξ) hq hζ hf hi
  have hg := h 0 le_rfl le_rfl f hd 0 (le_max_left _ _)
    (Cap.lowSmall_congr hQ he hf.2.2.2.2)
  exact hg.2.congr hQ he fun _ hG => initial_pass hq hζ hG

theorem good_record {H : Record K → Prop} (h : Outside P q ν.toMeasure ((r:ℝ)^(-(1:ℝ))) H)
    (hq : Regular q ν.toMeasure) (hr : 2 ≤ r) : ∃ ξ, H ξ := by
  obtain ⟨bad,hi,hb,hg⟩ := h
  by_contra! h
  have he : bad = fun _ => 1 :=
    funext fun ξ => (hi ξ).resolve_left fun hξ => h ξ (hg ξ hξ)
  rw [he,Screen.mean_eq hq _ (fun _ => true),P.cond_const hq,Real.rpow_neg_one] at hb
  exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hr : (1:ℝ) < r)).not_ge hb

theorem Local.initial (h : Local i j ν P A δ 1 d L R r p 0 0)
    (hset : Setting β ν i j) (hr : 2 ≤ r) :
    ∃ ζ, Start.Atom ν A L R r p (scaled i j ν R S) δ ζ := by
  obtain ⟨ζ,hi,hm,hk,ht,hg,_⟩ := h
  have hq := (Screen.signal_bounded hset S).regular ν.toMeasure
  obtain ⟨ξ,hξ⟩ := good_record hg hq hr
  have he : ζ = fun _ => ζ ξ := funext fun η => funext fun σ => hk σ η ξ (same_zero _ _)
  have hz : Start.Event (ζ ξ) := ⟨(hm ξ).mono (Screen.past_le _) le_rfl,hi ξ⟩
  rw [he] at ht hξ
  have ht' : Integrable (fun σ => 1 - ζ ξ σ) ν.toMeasure :=
    (integrable_const _).sub hz.int
  rw [total_const hq _ ht'] at ht
  have hQ := tame_scaled (ν := ν) (by have := hset.lower; omega : 2 ≤ N.val) hset.ne R S
  exact ⟨ζ ξ,hz,ht,fun _ hf => hξ.initial hq hQ hz hf⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
