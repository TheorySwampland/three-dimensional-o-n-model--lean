module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Frame
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Compensator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Dominate.Result

/-! A bound for fixed tables on a random subinterval. Project losses at the parent
of each report. The one-step regularity pays for moving the projection to that parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open MeasureTheory Finset Report Schatten Matrix

variable {V Ω W n I : Type} [Fintype W] [Fintype n] [MeasurableSpace Ω] {K : ℕ}
    {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {pass : I → Record K → Ω → ℝ} {g : ℕ → Record K → Ω → ℝ}
    {τ : Record K → ℕ} {Z : Record K → n → Ω → ℝ} {k : ℕ} {ξ : Record K}

theorem parent_le {T : Schatten.Tree W} (hT : T.Regular (1/4)) {X : W → Matrix n n ℝ}
    (hX : ∀ ω, (X ω).PosSemidef) (hk : T.Known (k+1) X) (ω : W) :
    Below (X ω) ((4:ℝ) • T.cond k X ω) := by
  have hp := Tree.cond_posSemidef (T := T) (s := k) hX ω
  refine (below_iff (hX ω).isHermitian (hp.smul (show (0:ℝ) ≤ 4 by norm_num)).isHermitian).mpr
    fun x => ?_
  let f : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => x ⬝ᵥ M *ᵥ x
      map_add' := fun M N => by rw [add_mulVec,dotProduct_add]
      map_smul' := fun t M => by rw [smul_mulVec,dotProduct_smul]; rfl }
  have h := hT.le_cond (X := fun η => f (X η)) (fun η => (posSemidef_iff.mp (hX η)).2 x)
    (hk.comp f) ω
  rw [← T.map_cond f k X ω] at h
  change f (X ω) ≤ f ((4:ℝ) • T.cond k X ω)
  rw [map_smul,smul_eq_mul]
  linarith

theorem child_le (hr : Regular q μ) {u : Record K → Ω → ℝ} (hu : ∀ η, Integrable (u η) μ)
    (hu₀ : ∀ η ω, 0 ≤ u η ω) {X : n → Ω → ℝ}
    (hz : ∀ a, Ladder.Walk.Tame μ (X a)) (k : ℕ) (ξ : Record K) :
    Below (frame P q μ u (k+1) ξ X) ((4:ℝ) • frame P q μ u k ξ X) := by
  have h := parent_le (k := k) (P.tree_regular hr) (X := fun η => frame P q μ u (k+1) η X)
    (frame_pos hr hu hu₀ hz _) (fun _ _ hs => frame_known hs _ _) ξ
  rwa [← frame_cond hr u X (k+1),(P.tree hr).cond_cond k.le_succ,frame_cond hr] at h

theorem loss_le (hr : Regular q μ) (h : Keeping P q pass g)
    {f : Record K → Ω → ℝ} (hf : ∀ η, Integrable (f η) μ)
    (hm : Match P q k f (loss g k)) (ht : Cut (P.tree hr) K τ) (hk : k ≤ τ ξ)
    (hz : ∀ a, Ladder.Walk.Tame μ (Z ξ a)) (hZ : ∀ η, Same k ξ η → Z η = Z ξ) :
    Below (frame P q μ (loss g k) (k+1) ξ (Z ξ))
      ((4:ℝ) • (P.tree hr).cond k (fun η => frame P q μ f (τ η) η (Z η)) ξ) := by
  have hu (η) : Integrable (loss g k η) μ :=
    (indicator_integrable (h.indicator k) (h.measurable k) η).sub
      (indicator_integrable (h.indicator (k+1)) (h.measurable (k+1)) η)
  rw [frame_until hr f ht hk hZ,hm.frame_eq hr hf hu hz ξ]
  exact child_le hr hu (fun η ω => sub_nonneg.mpr (h.anti _ _ η ω k.le_succ)) hz k ξ

/-- The two conclusions on fixed tables, without any normalization by the kept mass.
The family of times used here may depend on the path. -/
structure Fixed (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    (ζ : Record K → Ω → ℝ) (g : ℕ → Record K → Ω → ℝ)
    (Z : Record K → n → Ω → ℝ) (ξ : Record K) (s : Finset ℕ) (C : Matrix n n ℝ) : Prop where
  pos : C.PosSemidef
  current : ∀ k ∈ s, Below (frame P q μ ζ k ξ (Z ξ)) C
  lost : Below (∑ k ∈ s, frame P q μ (loss g k) (k+1) ξ (Z ξ)) C

omit [Fintype n] in
theorem sum_below {ι : Type} {A B : ι → Matrix n n ℝ} {s t : Finset ι} (hst : s ⊆ t)
    (hb : ∀ i ∈ t, (B i).PosSemidef) (h : ∀ i ∈ s, Below (A i) (B i)) :
    Below (∑ i ∈ s, A i) (∑ i ∈ t, B i) := by
  classical
  refine (Below.sum h).trans ?_
  rw [Below,← sum_sdiff hst,add_sub_cancel_right]
  exact posSemidef_sum _ fun i hi => hb i (mem_sdiff.mp hi).1

/-- For the same frozen readings, control both the current second moments and
the sum of the losses by a single random matrix. No stopping-time assumption
on the selected subset of times is needed. -/
theorem project_fixed {p : ℝ} (hp : 3 < p) : ∃ c ≥ (0:ℝ), ∀ {V Ω I n : Type}
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {pass : I → Record K → Ω → ℝ}
    {g : ℕ → Record K → Ω → ℝ} (_ : Keeping P q pass g) (_ : Signal q) (hr : Regular q μ)
    (b : I), (∀ η, Measurable (pass b η)) → (∀ η ω, pass b η ω = 0 ∨ pass b η ω = 1) →
    ∀ {τ : Record K → ℕ}, Cut (P.tree hr) K τ → ∀ (s : Record K → Finset ℕ)
      (Z : Record K → n → Ω → ℝ), (∀ ξ a, Ladder.Walk.Tame μ (Z ξ a)) →
      (∀ ξ, s ξ ⊆ range K) → (∀ ξ, ∀ k ∈ s ξ, k ≤ τ ξ ∧ ∀ η, Same k ξ η → Z η = Z ξ) →
      ∃ C : Record K → Matrix n n ℝ, (∀ ξ, Fixed P q μ (pass b) g Z ξ (s ξ) (C ξ)) ∧
        (P.tree hr).mixed p (7/2) C ≤
          c * (P.tree hr).mixed p (7/2) (fun ξ => frame P q μ (pass b) (τ ξ) ξ (Z ξ)) := by
  have hp₀ : 0 < p := by linarith
  obtain ⟨A,hA,common⟩ := common_cond (p := p) (q := 7/2) (by linarith) (by norm_num)
  obtain ⟨B,hB,comp⟩ := compensator (q := 7/2) (by norm_num) (by norm_num) hp
  refine ⟨A+8*B,by positivity,?_⟩
  intro V Ω I n _ _ _ K P q μ _ pass g h hq hr b hpass hind τ ht s Z hz hs hZ
  obtain ⟨f,hf,hf₀,hf₁,hf₂⟩ := allocate h hq hr b hpass hind
  let T := P.tree hr
  let H (ξ) := frame P q μ (pass b) (τ ξ) ξ (Z ξ)
  have hi (ξ) : Integrable (pass b ξ) μ := indicator_integrable hind hpass ξ
  have hH (ξ) : (H ξ).PosSemidef :=
    frame_pos hr hi (fun η ω => (indicator_mem hind η ω).1) (hz ξ) _ _
  obtain ⟨U,hU,hU',hab⟩ := common T hH (K+1)
  let X (k : ℕ) (ξ) := if k < K then frame P q μ (f k) (τ ξ) ξ (Z ξ) else 0
  have hX (k ξ) : (X k ξ).PosSemidef := by
    unfold X
    split_ifs with hlt
    · exact frame_pos hr (hf k hlt) (hf₀ k) (hz ξ) _ _
    exact PosSemidef.zero
  have ex (k) (hk : k ∈ range K) :
      X k = fun ξ => frame P q μ (f k) (τ ξ) ξ (Z ξ) := by
    funext ξ
    unfold X
    rw [ite_eq_left (mem_range.mp hk)]
  let D (ξ) := ∑ k ∈ range K, T.cond k (X k) ξ
  have he (k ξ) : (T.cond k (X k) ξ).PosSemidef := Tree.cond_posSemidef (hX k) ξ
  have hd (ξ) : (D ξ).PosSemidef := posSemidef_sum _ fun k _ => he k ξ
  have hd' : T.mixed p (7/2) D ≤ B * (2 * T.mixed p (7/2) H) := by
    refine (comp T hX K).trans (mul_le_mul_of_nonneg_left ?_ hB)
    have h₂ (ξ) : Below (∑ k ∈ range K, X k ξ) ((2:ℝ) • H ξ) := by
      rw [sum_congr rfl (fun k hk => congrFun (ex k hk) ξ),
        ← frame_sum hr (range K) (fun k hk => hf k (mem_range.mp hk)) (hz ξ)]
      unfold H
      rw [← frame_smul]
      exact frame_le hr (fun η => integrable_finsetSum _ fun k hk => hf k (mem_range.mp hk) η)
        (fun η => (hi η).const_mul _) hf₁ (hz ξ) _ _
    refine (T.mixed_mono hp₀.le (show (1:ℝ) ≤ 7/2 by norm_num)
      (fun ξ => posSemidef_sum _ fun k _ => hX k ξ) h₂).trans_eq ?_
    rw [T.mixed_smul hp₀ (by norm_num),abs_of_pos (by norm_num)]
  refine ⟨fun ξ => U ξ + (4:ℝ) • D ξ,fun ξ => ⟨(hU ξ).add ((hd ξ).smul (by norm_num)),?_,?_⟩,?_⟩
  · intro k hk
    have hu := hab k (Nat.lt_succ_of_le (mem_range.mp (hs ξ hk)).le) ξ
    unfold H T at hu
    rw [frame_until hr _ ht (hZ ξ k hk).1 (hZ ξ k hk).2] at hu
    refine hu.trans ?_
    rw [Below,add_sub_cancel_left]
    exact (hd ξ).smul (by norm_num)
  · have h₂ : Below (∑ k ∈ s ξ, frame P q μ (loss g k) (k+1) ξ (Z ξ)) ((4:ℝ) • D ξ) := by
      unfold D
      rw [smul_sum]
      refine sum_below (hs ξ) (fun k _ => (he k ξ).smul (by norm_num)) ?_
      intro k hk
      have hk' := hs ξ hk
      rw [ex k hk']
      exact loss_le hr h (hf k (mem_range.mp hk')) (hf₂ k (mem_range.mp hk')) ht
        (hZ ξ k hk).1 (hz ξ) (hZ ξ k hk).2
    refine h₂.trans ?_
    rw [Below,add_sub_cancel_right]
    exact hU ξ
  · refine (T.mixed_add_le (p := p) (q := 7/2) (by linarith) (by norm_num) U
      (fun ξ => (4:ℝ) • D ξ)).trans ?_
    rw [T.mixed_smul hp₀ (by norm_num),abs_of_pos (by norm_num)]
    exact (add_le_add hU' (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 4))).trans_eq
      (show A * T.mixed p (7/2) H + 4 * (B * (2 * T.mixed p (7/2) H)) =
        (A + 8*B) * T.mixed p (7/2) H by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
