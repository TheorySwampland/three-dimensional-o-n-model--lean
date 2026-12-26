module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Local.Prepare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Sum

/-! Choose parameters simultaneously for the initial tests and the tests on the protocol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Filter

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The budget for exceptional records may be chosen after the bound on the
number of tests. Both bounds are fixed before choosing the order range. -/
def Combined (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ a > (0:ℝ), ∃ A₀ ≥ (10:ℝ), ∀ A ≥ A₀, ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ δ > (0:ℝ), ∀ γ > (0:ℝ), ∃ D ≥ (0:ℝ), ∃ η₁ > 0,
    ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ c C : ℝ, 0 < c → ∀ B : ℝ, ∃ d : ℝ,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Late i j ν η C₀ fun R =>
      let w := (n:ℝ)^(-a)
      1 ≤ R ∧ 288 ≤ firstOrder κ n ∧ 0 < w ∧ w ≤ 1/8 ∧ ∃ m₀ : ℕ,
        ∀ (s τ : ℝ), 0 < s → s ≤ 1 → 0 < τ → τ ≤ 1 →
        ∀ (K m : ℕ) (P : Protocol ↥(slab s w R) K)
          (step : ↥(slab s w R) × Fin m ≃ Fin K), m₀ ≤ m →
          Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C →
          ∀ r, firstOrder κ n ≤ r → r ≤ lastOrder A R →
          ∀ (p : ℤ) (l b : ℕ), Possible (slab s w R) A R r p → Short P step D R r p l b →
            Local i j ν P A δ B d (firstOrder κ n) R r p l b

theorem combined (h : Setting β ν i j) (hf : FinePoint i j ν) (hs : Subspace i j ν) :
    Combined i j ν := by
  intro a ha
  obtain ⟨A₁,h₁⟩ := prior h
  obtain ⟨A₂,h₂⟩ := hs
  refine ⟨max 10 (max A₁ A₂),le_max_left _ _,fun A hA => ?_⟩
  obtain ⟨hA,hA'⟩ := max_le_iff.mp hA
  have hA₀ : 0 ≤ A := by linarith
  obtain ⟨Z,η₁,hη₁,hprior⟩ := h₁ A (le_of_max_le_left hA')
  obtain ⟨δ,hδ,hproj⟩ := h₂ A (le_of_max_le_right hA')
  refine ⟨a/(A+1),by positivity,fun κ hκ hκ' => ⟨δ,hδ,fun γ hγ => ?_⟩⟩
  obtain ⟨D,hD,η₂,hη₂,hproj⟩ := hproj γ hγ
  obtain ⟨η₃,hη₃,hf₁⟩ := hf.full hA₀ (by norm_num : 2 ≤ 2*500)
  obtain ⟨η₄,hη₄,hf₂⟩ := hf.full hA₀ (le_refl 2)
  refine ⟨D,hD,min (1/20) (min (min η₁ η₂) (min η₃ η₄)),by positivity,
    fun η hη hη' C₀ c C hc B => ?_⟩
  obtain ⟨hη',hh⟩ := le_min_iff.mp hη'
  simp only [le_min_iff] at hh
  obtain ⟨Ru,hu⟩ := Screen.late_unit h hη hη' C₀
  obtain ⟨r₁,R₁,hz⟩ := hprior η hη hh.1.1 C₀
  obtain ⟨J,r₂,R₂,hp⟩ := hproj η hη hh.1.2 C₀ c C hc (max B 0+1)
  obtain ⟨B₁,hB₁,r₃,R₃,hf₁⟩ := hf₁ η hη hh.2.1 C₀
  obtain ⟨B₂,hB₂,r₄,R₄,hf₂⟩ := hf₂ η hη hh.2.2 C₀
  obtain ⟨r₅,ht⟩ := (prepare (δ := δ) h (translation h) hA hκ' hB₁ hB₂ Z B J).exists_forall_of_atTop
  let r₀ := max 288 (max r₅ (max (max r₁ r₂) (max r₃ r₄)))
  have hw : Tendsto (fun n : ℕ => (n:ℝ)^(-a)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀,hn₀⟩ := (((Joint.first_large hκ).eventually_ge_atTop r₀).and
    ((eventually_ge_atTop 1).and (hw.eventually_le_const
      (by norm_num : (0:ℝ) < 1/8)))).exists_forall_of_atTop
  refine ⟨6*Z+3*(B₁+5*(A+2))+9/2,n₀,fun n hn =>
    ⟨max Ru (max (max R₁ R₂) (max R₃ R₄)),fun R hR hrec => ?_⟩⟩
  simp only [max_le_iff] at hR
  obtain ⟨hR₀,hY⟩ := hu R hR.1 hrec
  obtain ⟨hL,hn,hw⟩ := hn₀ n hn
  have hw₀ : 0 < (n:ℝ)^(-a) := by have : 0 < n := hn; positivity
  refine ⟨hR₀,(le_max_left _ _).trans hL,hw₀,hw,⌈(lastOrder A R:ℝ)^D⌉₊,?_⟩
  intro s τ hs hs' hτ hτ' K m P step hm hface r hr hl p l b hpos hshort
  have hr' := hL.trans hr
  simp only [r₀,max_le_iff] at hr'
  have hm' : (r:ℝ)^D ≤ m :=
    (Real.rpow_le_rpow (Nat.cast_nonneg r) (Nat.cast_le.mpr hl) hD).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  obtain ⟨hh,hz⟩ := hz R hR.2.1.1 hrec r hr'.2.2.1.1 hl s _ hw p hpos
  have hp := hp R hR.2.1.2 hrec r hr'.2.2.1.2 hl s _ τ hs hs' hw₀ hw hτ hτ'
    K m P step hm' hface p l b hpos hshort
  exact ht r hr'.2.1 n hn R s p (by linarith) hh hz
    (hf₁ R hR.2.2.1 hrec r hr'.2.2.2.1) (hf₂ R hR.2.2.2 hrec r hr'.2.2.2.2) hshort hp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
