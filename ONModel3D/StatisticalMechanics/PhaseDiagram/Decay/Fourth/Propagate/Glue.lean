module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Laplace
public import Mathlib.Topology.MetricSpace.Basic

/-! A form which is additive on smooth functions vanishes when it vanishes on small
pieces around every point of the supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open Metric Finset
open scoped ContDiff

variable {p q h k : Space → ℝ}

/-- Additivity on finite families of smooth functions. -/
def Additive (T : (Space → ℝ) → ℝ) : Prop :=
  ∀ (I : Finset (Fin 3 → ℕ)) (F : (Fin 3 → ℕ) → Space → ℝ), (∀ i ∈ I, Smooth (F i)) →
    T (∑ i ∈ I, F i) = ∑ i ∈ I, T (F i)

/-- A smooth function supported in the support of `p` and in a ball. -/
structure Piece (p : Space → ℝ) (c : Space) (r : ℝ) (f : Space → ℝ) : Prop where
  smooth : Smooth f
  sub : tsupport f ⊆ tsupport p
  ball : tsupport f ⊆ ball c r

theorem glue_uniform {T : (Space → ℝ) → ℝ} (hT : Additive T) (hp : Smooth p) {δ : ℝ} (hδ : 0 < δ)
    (H : ∀ x ∈ tsupport p, ∀ f, Piece p x δ f → T f = 0) : T p = 0 := by
  obtain ⟨A,hA⟩ := hp.compact.isCompact.isBounded.exists_norm_le
  have hs : 0 < δ/5 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_ge ((A + δ/5) / (δ/5))
  rw [div_le_iff₀ hs,mul_comm] at hn
  have hF (α : Fin 3 → ℕ) : Smooth fun x => p x * cell (δ/5) (label n α) x :=
    smooth_mul (cell_smooth _ _) hp
  rw [split hs (fun x hx => hA x (subset_tsupport p hx)) hn,hT _ _ fun α _ => hF α]
  refine sum_eq_zero fun α _ => ?_
  by_cases h0 : ∃ x, p x * cell (δ/5) (label n α) x ≠ 0
  · obtain ⟨x,hx⟩ := h0
    refine H x (subset_tsupport p (left_ne_zero_of_mul hx)) _
      ⟨hF α,tsupport_mul_subset_left,tsupport_mul_subset_right.trans
        ((cell_tsupport hs _).trans (closedBall_subset_ball' ?_))⟩
    have := cell_support hs (right_ne_zero_of_mul hx)
    rw [dist_comm,dist_eq_norm]
    linarith
  · push Not at h0
    rw [funext h0]
    change T 0 = 0
    simpa using hT ∅ (fun _ => 0) (by simp)

theorem glue_one {T : (Space → ℝ) → ℝ} (hT : Additive T) (hp : Smooth p)
    (H : ∀ x ∈ tsupport p, ∃ r > 0, ∀ f, Piece p x r f → T f = 0) : T p = 0 := by
  choose! r hr H using H
  obtain ⟨δ,hδ,hL⟩ := lebesgue_number_lemma_of_metric (c := fun x : tsupport p => ball x.1 (r x))
    hp.compact (fun _ => isOpen_ball)
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr x hx)⟩
  refine glue_uniform hT hp hδ fun x hx f hf => ?_
  obtain ⟨w,hw⟩ := hL x hx
  exact H w w.2 f ⟨hf.smooth,hf.sub,hf.ball.trans hw⟩

theorem glue_four {T : (Space → ℝ) → (Space → ℝ) → (Space → ℝ) → (Space → ℝ) → ℝ}
    (h1 : ∀ q h k, Smooth q → Smooth h → Smooth k → Additive fun p => T p q h k)
    (h2 : ∀ p h k, Smooth p → Smooth h → Smooth k → Additive fun q => T p q h k)
    (h3 : ∀ p q k, Smooth p → Smooth q → Smooth k → Additive fun h => T p q h k)
    (h4 : ∀ p q h, Smooth p → Smooth q → Smooth h → Additive fun k => T p q h k)
    (hp : Smooth p) (hq : Smooth q) (hh : Smooth h) (hk : Smooth k)
    (H : ∀ c ∈ tsupport p, ∀ d ∈ tsupport q, ∀ y ∈ tsupport h, ∀ z ∈ tsupport k, ∃ r > 0,
      ∀ p' q' h' k', Piece p c r p' → Piece q d r q' → Piece h y r h' → Piece k z r k' →
        T p' q' h' k' = 0) : T p q h k = 0 := by
  let K : Set (Space × Space × Space × Space) :=
    tsupport p ×ˢ (tsupport q ×ˢ (tsupport h ×ˢ tsupport k))
  have hK : IsCompact K := hp.compact.isCompact.prod
    (hq.compact.isCompact.prod (hh.compact.isCompact.prod hk.compact.isCompact))
  have H' (w : K) : ∃ r > 0, ∀ p' q' h' k', Piece p w.1.1 r p' → Piece q w.1.2.1 r q' →
      Piece h w.1.2.2.1 r h' → Piece k w.1.2.2.2 r k' → T p' q' h' k' = 0 :=
    H _ w.2.1 _ w.2.2.1 _ w.2.2.2.1 _ w.2.2.2.2
  choose r hr H' using H'
  obtain ⟨δ,hδ,hL⟩ := lebesgue_number_lemma_of_metric (c := fun w : K => ball w.1 (r w))
    hK (fun _ => isOpen_ball) fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  refine glue_uniform (T := fun p => T p q h k) (h1 q h k hq hh hk) hp hδ
    fun c hc p' hp' => ?_
  refine glue_uniform (T := fun q => T p' q h k) (h2 p' h k hp'.smooth hh hk) hq hδ
    fun d hd q' hq' => ?_
  refine glue_uniform (T := fun h => T p' q' h k) (h3 p' q' k hp'.smooth hq'.smooth hk) hh hδ
    fun y hy h' hh' => ?_
  refine glue_uniform (T := fun k => T p' q' h' k) (h4 p' q' h' hp'.smooth hq'.smooth hh'.smooth)
    hk hδ
    fun z hz k' hk' => ?_
  obtain ⟨w,hw⟩ := hL (c,d,y,z) ⟨hc,hd,hy,hz⟩
  have e (u : Space × Space × Space × Space) (h1 : dist u.1 c < δ) (h2 : dist u.2.1 d < δ)
      (h3 : dist u.2.2.1 y < δ) (h4 : dist u.2.2.2 z < δ) : dist u w.1 < r w :=
    hw (by simp only [mem_ball,Prod.dist_eq,sup_lt_iff]; exact ⟨h1,h2,h3,h4⟩)
  simp only [Prod.dist_eq,sup_lt_iff] at e
  refine H' w p' q' h' k' ⟨hp'.smooth,hp'.sub,fun x hx => ?_⟩ ⟨hq'.smooth,hq'.sub,fun x hx => ?_⟩
    ⟨hh'.smooth,hh'.sub,fun x hx => ?_⟩ ⟨hk'.smooth,hk'.sub,fun x hx => ?_⟩
  · exact (e (x,d,y,z) (hp'.ball hx) (by simpa) (by simpa) (by simpa)).1
  · exact (e (c,x,y,z) (by simpa) (hq'.ball hx) (by simpa) (by simpa)).2.1
  · exact (e (c,d,x,z) (by simpa) (by simpa) (hh'.ball hx) (by simpa)).2.2.1
  · exact (e (c,d,y,x) (by simpa) (by simpa) (by simpa) (hk'.ball hx)).2.2.2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
