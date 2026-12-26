module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Choice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Sum

/-! Use the two static inputs for every test in the same polynomial cover. Both
the ordinary thresholds and the adaptive subdivisions are made for the actual kept event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Filter MeasureTheory Report


variable {N : ℕ+} {S : Finset Site} {K L J R : ℕ} {P : Protocol ↥S K} {i j : Fin N}
    {ν : ProbabilityMeasure (SpinConfiguration N)} {A : ℝ} {I : Type}
    {𝒯 : Test i j ν R L J A P I} {g : ℕ → Record K → SpinConfiguration N → ℝ}
    {d d' err cost : ℝ}

/-- The trial for a given member of the family. -/
def trial (hN : 2 ≤ N.val) (hij : i ≠ j) (hR : 0 < R)
    (hs : ∀ x : ↥S, 0 < x.val 0 ∧ x.val 0 ≤ (R:ℤ))
    (hg : Keeping P (signal i j S) 𝒯.pass g) (b : I) : Trial N S K (𝒯.order b) where
  i := i
  j := j
  two := hN
  ne := hij
  ν := ν
  A := A
  L := L
  R := R
  Rpos := hR
  slab := hs
  p := 𝒯.mirror b
  P := P
  start := 𝒯.start b
  stop := 𝒯.stop b
  seg := 𝒯.segment b
  last := (𝒯.stop b).isLt
  ζ := 𝒯.pass b
  indicator := 𝒯.indicator b
  meas ξ := (𝒯.measurable b ξ).mono (Screen.past_le _) le_rfl
  g := g
  keep := ⟨hg.known,hg.measurable,hg.indicator,hg.anti,fun _ => hg.compare b,fun _ => hg.pass b⟩

variable (hN : 2 ≤ N.val) (hij : i ≠ j) (hR : 0 < R)
    (hs : ∀ x : ↥S, 0 < x.val 0 ∧ x.val 0 ≤ (R:ℤ))
    (hg : Keeping P (signal i j S) 𝒯.pass g)

theorem trial_moment (h : Static 𝒯 d' err) (b : I) :
    (trial hN hij hR hs hg b).Moment ((𝒯.order b : ℝ)^d') := by
  intro e t u hu hu' B hB
  unfold Trial.tree
  rw [Protocol.tree_moment]
  exact h.low g hg b e t u hu hu' B hB

theorem trial_high (b : I) (k : ℕ) (ξ : Record K) (h : High 𝒯 b k ξ) :
    (trial hN hij hR hs hg b).BoundAt k ξ :=
  (trial hN hij hR hs hg b).boundAt_of_high k ξ h

theorem trial_active (b : I) (l : Fin K) (ξ : Record K)
    (hl : 𝒯.start b ≤ l) (hl' : l ≤ 𝒯.stop b)
    (h : ∀ k : Fin K, 𝒯.start b ≤ k → k ≤ l → (trial hN hij hR hs hg b).Good k ξ) :
    (trial hN hij hR hs hg b).Active ξ l := by
  refine ⟨hl,hl',fun k hk he => ?_⟩
  exact h ⟨k,he.trans_lt l.isLt⟩ hk he

theorem cover_tail [Fintype I] (h : Joint.Cover 𝒯 d cost) (D : ℝ) :
    (∑ b, (𝒯.order b:ℝ)^(-D)) ≤ ∑ r ∈ Icc L J, (r:ℝ)^d * (r:ℝ)^(-D) := by
  rw [← sum_fiberwise_of_maps_to (t := Icc L J) (g := 𝒯.order) (fun b _ => mem_Icc.mpr (𝒯.range b))]
  refine sum_le_sum fun r hr => ?_
  refine (sum_le_card_nsmul _ _ ((r:ℝ)^(-D)) fun b hb => ?_).trans ?_
  · rw [(mem_filter.mp hb).2]
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.count r (mem_Icc.mp hr).1 (mem_Icc.mp hr).2)
    (Real.rpow_nonneg r.cast_nonneg _)

/-- Uniformity over the family. The first error is for (2). The remaining ones
pay for each individual dynamic estimate. -/
theorem family [Fintype I] (h : Static 𝒯 d' err) (hc : Joint.Cover 𝒯 d cost)
    (D : ℝ) (v : I → ℝ)
    (hp : ∀ b, let T := trial hN hij hR hs hg b
      Usually T.tree (fun ξ => (∀ k, T.start ≤ k → k ≤ T.stop → T.BoundAt k ξ) →
        T.Success ξ (v b)) ((𝒯.order b:ℝ)^(-D))) :
    ∃ bad : Record K → ℝ, (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧
      P.mean (signal i j S) ν.toMeasure bad ≤ err +
        (∑ r ∈ Icc L J, (r:ℝ)^d * (r:ℝ)^(-D)) ∧
      ∀ ξ, bad ξ = 0 → ∀ b, (trial hN hij hR hs hg b).Success ξ (v b) := by
  obtain ⟨raw,he,hmean,hh⟩ := h.high
  have hr := (signal_amp hN hij S).regular ν.toMeasure
  let T := P.tree hr
  have hraw : Usually T (fun ξ => raw ξ = 0) err := by
    have e : miss (fun ξ => raw ξ = 0) = raw := by
      funext ξ
      rcases he ξ with hξ | hξ <;> simp [miss,hξ]
    rw [Usually,e,Protocol.tree_mean]
    exact hmean
  let U (b) := trial hN hij hR hs hg b
  let ok (ξ : Record K) (b) := (∀ k, (U b).start ≤ k → k ≤ (U b).stop → (U b).BoundAt k ξ) →
    (U b).Success ξ (v b)
  have h₁ (b) : Usually T (fun ξ => ok ξ b) ((𝒯.order b:ℝ)^(-D)) := hp b
  have h₂ := hraw.and ((Usually.univ h₁).mono (cover_tail hc D))
  let pass (ξ) := raw ξ = 0 ∧ ∀ b, ok ξ b
  refine ⟨miss pass,miss_eq pass,?_,fun ξ hξ b => ?_⟩
  · rw [← P.tree_mean hr]
    exact h₂
  obtain ⟨h₃,h₄⟩ := (miss_zero pass ξ).mp hξ
  exact h₄ b fun k hk hk' => trial_high hN hij hR hs hg b k ξ
    (hh ξ h₃ b k hk (hk'.trans (Nat.le_succ _)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
