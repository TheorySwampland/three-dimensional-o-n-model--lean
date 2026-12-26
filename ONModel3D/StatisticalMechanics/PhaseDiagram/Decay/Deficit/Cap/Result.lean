module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Family

/-! The screened family for the joint stop. Use the common bound with the tests
for which the two static estimates were made. All subdivisions are internal, leaving a
single piece in the interface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Filter MeasureTheory Report


variable {N : ℕ+} {S : Finset Site} {K L J R : ℕ} {P : Protocol ↥S K} {i j : Fin N}
    {ν : ProbabilityMeasure (SpinConfiguration N)} {A : ℝ} {I : Type} [Fintype I]
    {𝒯 : Test i j ν R L J A P I}
    {d d' err cost : ℝ}

/-- At a fixed radius, sum the exceptional sets and expose the bounds on any active
prefix. No loss condition on the kept event is needed for this implication. -/
theorem pieces (hN : 2 ≤ N.val) (hij : i ≠ j) (hR : 0 < R)
    (hs : ∀ x : ↥S, 0 < x.val 0 ∧ x.val 0 ≤ (R:ℤ))
    (h : Static 𝒯 d' err) (hc : Joint.Cover 𝒯 d cost)
    (D budget keep : ℝ) (he : err + (∑ r ∈ Icc L J, (r:ℝ)^d * (r:ℝ)^(-D)) ≤ budget)
    (hp : ∀ r ≥ L, ∀ T : Trial N S K r, T.Moment ((r:ℝ)^d') →
      ∀ v : ℝ, (r:ℝ)^(-0.03:ℝ) ≤ v →
        Usually T.tree (fun ξ => (∀ k, T.start ≤ k → k ≤ T.stop → T.BoundAt k ξ) →
          T.Success ξ v) ((r:ℝ)^(-D))) :
    Joint.Pieces 𝒯 0 keep budget := by
  classical
  intro g hg _ G E v hv
  obtain ⟨bad,hb,hb',hb₁⟩ := family hN hij hR hs hg h hc D v fun b =>
    hp (𝒯.order b) (𝒯.range b).1 (trial hN hij hR hs hg b)
      (trial_moment hN hij hR hs hg h b) (v b) (hv b).1
  refine ⟨fun _ _ _ => 0,bad,fun _ _ => known_const _,fun _ _ _ _ _ => le_rfl,
    fun _ _ _ => by simp,hb,hb'.trans he,?_⟩
  intro ξ hξ b e t u hu hu' w
  let T := trial hN hij hR hs hg b
  let act (l : Fin K) : Prop := 𝒯.start b ≤ l ∧ l ≤ 𝒯.stop b ∧ 0 = w ∧
    ∀ l' : Fin K, 𝒯.start b ≤ l' → l' ≤ l → T.Good l' ξ
  obtain ⟨h₁,h₂⟩ := hb₁ ξ hξ b e t u hu hu' act fun l hl =>
    trial_active hN hij hR hs hg b l ξ hl.1 hl.2.1 hl.2.2.2
  refine ⟨h₁,le_trans (le_of_eq ?_) h₂⟩
  refine congrArg (fun M => Schatten.norm (7/2) M ^ (1/2 : ℝ)) ?_
  refine sum_congr rfl fun l _ => ?_
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem budget_pair {x : ℕ} (hx : 2 ≤ x) (p : ℕ) :
    (x:ℝ)^(-((p+1:ℕ):ℝ)) + (x:ℝ)^(-((p+1:ℕ):ℝ)) ≤ (x:ℝ)^(-(p:ℝ)) := by
  have h : 2 ≤ (x:ℝ) := by exact_mod_cast hx
  have h₀ : 0 < (x:ℝ) := by linarith
  rw [← two_mul,Nat.cast_add,Nat.cast_one,neg_add,Real.rpow_add h₀,Real.rpow_neg_one,
    mul_left_comm,← div_eq_mul_inv]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one h₀).mpr h)

theorem pieces_eventually (hN : 2 ≤ N.val) (hij : i ≠ j) {κ : ℝ} (hκ : 0 < κ)
    (d d' : ℝ) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset Site} {K R J : ℕ} {A cost keep : ℝ}
      {P : Protocol ↥S K} {I : Type} [Fintype I] {𝒯 : Test i j ν R (firstOrder κ n) J A P I},
      0 < R → (∀ x : ↥S, 0 < x.val 0 ∧ x.val 0 ≤ (R:ℤ)) →
      Static 𝒯 d' ((n:ℝ)^(-((p+1:ℕ):ℝ))) → Joint.Cover 𝒯 d cost →
        Joint.Pieces 𝒯 0 keep ((n:ℝ)^(-(p:ℝ))) := by
  obtain ⟨D,hD⟩ := Joint.sum_pow hκ d (p+1)
  obtain ⟨r₀,hr₀⟩ := Trial.cap_order d' D
  filter_upwards [eventually_ge_atTop 2,hD,(Joint.first_large hκ).eventually_ge_atTop r₀]
    with n hn hn' hL
  intro S K R J A cost keep P I _ 𝒯 hR hs h hc
  exact pieces hN hij hR hs h hc D _ _
    ((add_le_add le_rfl (hn' J)).trans (budget_pair hn p)) fun r hr =>
      hr₀ r (hL.trans hr)

/-- The static estimates on the same screened family supply all matrix bounds of the
joint stop, with an arbitrary polynomial bound on the bad mass. -/
theorem screened (hN : 2 ≤ N.val) (hij : i ≠ j) (h : Input i j ν) : Joint.Screened i j ν := by
  intro a ha ha'
  obtain ⟨A₀,hA₀⟩ := h a ha ha'
  refine ⟨A₀,fun A hA => ?_⟩
  obtain ⟨κ₀,hκ₀,hk⟩ := hA₀ A hA
  refine ⟨κ₀,hκ₀,fun κ hκ hκ' => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hk κ hκ hκ'
  refine ⟨b,hb,fun β _ γ hγ => ?_⟩
  obtain ⟨η₁,hη₁,hη'⟩ := hb' γ hγ
  refine ⟨η₁,hη₁,fun η hη hη'' C₀ c C hc p => ?_⟩
  obtain ⟨d,d',n₀,hn₀⟩ := hη' η hη hη'' C₀ c C hc (p+1)
  obtain ⟨n₁,hn₁⟩ := (pieces_eventually (ν := ν) hN hij hκ d d' p).exists_forall_of_atTop
  refine ⟨d,0,max n₀ n₁,fun n hn => ?_⟩
  obtain ⟨R₀,hR₀⟩ := hn₀ n ((le_max_left _ _).trans hn)
  refine ⟨max R₀ 1,fun R hR hr => ?_⟩
  obtain ⟨m₀,hm₀⟩ := hR₀ R ((le_max_left _ _).trans hR) hr
  refine ⟨m₀,fun s τ hs hs' hτ hτ' K m P step hm hp => ?_⟩
  obtain ⟨I,hI,𝒯,hc',hs₁⟩ := hm₀ s τ hs hs' hτ hτ' K m P step hm hp
  refine ⟨I,hI,𝒯,hc',hn₁ n ((le_max_right _ _).trans hn)
    ((le_max_right _ _).trans hR) ?_ hs₁ hc'⟩
  intro x
  exact ⟨(mem_filter.mp x.property).2.1,(mem_Icc.mp (mem_filter.mp x.property).1).2 0⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
