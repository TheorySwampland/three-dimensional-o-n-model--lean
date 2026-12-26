module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate.Grid

/-! Fixed-grid bounds with all analytic input discharged at a fast record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

structure Bounds (A : Layout B f) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R g W k K o : ℕ) (P b s ε η : ℝ) (r : Fin n → Fin B) (D : Finset (Tag f n)) : Prop where
  scales : Rough.Scales g W R s
  good : A.Good g W R k K ε b
  one : 1 ≤ P
  plain : ∀ ξ, |Resample.slice A i j ν R K W r D ξ| ≤ value P (R/W:ℝ) s ε η #D
  coarse : ∀ ξ (c : Fin 3), c ≠ 0 → ∀ u, room K b ≤ u → ∀ Y : ℝ, 0 < Y → Y ≤ 24*u →
    ∀ S : Finset (Fin n), S.Nonempty → (∀ t ∈ S, Vacant A D ξ c u (.inr t)) →
      |Resample.slice A i j ν R K W r D ξ| ≤ value P (R/W:ℝ) s ε η #D *
        discount (R/W:ℝ) Y o #S #D
  high : ∀ ξ (c : Fin 3), c ≠ 0 → ∀ u, room K b ≤ u →
    ∀ F : Finset (Fin f), F.Nonempty → (∀ t ∈ F, Vacant A D ξ c u (.inl t)) →
      |Resample.slice A i j ν R K W r D ξ| ≤ value P (R/W:ℝ) s ε η #D *
        discount (R/W:ℝ) ((R/W:ℝ)^ε) k #F #D
  alone : ∀ ξ t, Alone A K r D t → |Resample.slice A i j ν R K W r D ξ| ≤
    value P (R/W:ℝ) s ε η #D * discount (R/W:ℝ) ((R/W:ℝ)^ε) k 1 #D

theorem bounds_of_setup (hs : Setup i j ν R g W #D l d J C L s η)
    (hp : Budget K o k b P) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (ho : 1 ≤ o) (hK : 2*o ≤ K) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hx : Source.gain * b ≤ (R/W:ℝ)^ε) (r : Fin n → Fin B) :
    Bounds A i j ν R g W k K o (P*cost b C L) b s ε η r D := by
  have h₁ := cost_one (zero_le_one.trans h.shift.one_le) hs.joint.bnd hL
  refine ⟨hs.scales,h,one_le_mul_of_one_le_of_one_le hp.one h₁,plain_grid hs hp h he r,
    fun _ _ hc _ hu _ hy hY _ hne hS => pair_grid hs hp h he ho hK hu hc hy hY r hne hS,?_,?_⟩
  · intro ξ c hc u hu F hne hF
    exact high_grid hs hp h he hk hx (fun t ht => (hF t ht).inside) hne
      (fun t ht => by simpa [Layout.except] using (hF t ht).ordinary)
      (.inr ⟨c,hc,rfl⟩) fun _ hz hv => distant_clear h hs.scales.w_one hu hc
        (by have := hs.gap; omega) hF hz hv
  · intro ξ t ht
    simpa only [card_singleton] using high_grid hs hp h he hk hx
      (F := {t}) (r := r) (ξ := ξ) (by simpa using ht.inside) (singleton_nonempty _)
      (by simpa using ht.regular) (.inl rfl) fun _ hz hv => ht.clear h hs.gap hz hv

theorem fixed_record {β : ℝ} (h : Setting β ν i j) (hs : 0 < s)
    (hη : 0 < η) (hη' : η ≤ 0.0001) (he : 0 ≤ ε)
    (ho : 1 ≤ o) (hK : 2*o ≤ K) (hk : 1 ≤ k) (b C₀ : ℝ) :
    ∃ P ≥ (1:ℝ), ∀ R : ℕ, IsRecord (double i j ν) (1+η) C₀ R →
      ∀ g W : ℕ, Rough.Scales g W R s → Source.gain * b ≤ (R/W:ℝ)^ε →
        ∀ B f n : ℕ, ∀ A : Layout B f, A.Good g W R k K ε b →
        ∀ r : Fin n → Fin B, ∀ D : Finset (Tag f n), (#D:ℝ) ≤ 2*(R/W:ℝ)^s →
        Bounds A i j ν R g W k K o P b s ε η r D := by
  obtain ⟨C,hC,L,hL,h₀⟩ := record h hs hη hη' C₀
  obtain ⟨P,hP⟩ := budget K o k b
  refine ⟨max 1 (P*cost b C L),le_max_left _ _,fun R hr g W hw hx B f n A hA r D hm => ?_⟩
  obtain ⟨l,d,J,h₁⟩ := h₀ R hr g W hw #D hm
  have h₂ := cost_one (zero_le_one.trans hA.shift.one_le) hC hL
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hP.one h₂)]
  exact bounds_of_setup h₁ hP hA he ho hK hk hL hx r

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate
end
