module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Test
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Field

/-! Union over the deterministic intervals and all suborders of the same tests.
The loss in screening and the bad-record probability are accounted for separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report

variable {N : ℕ+} {S : Finset Site} {K m L J R r : ℕ} {A D s w : ℝ}
  {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The two estimates required for one short interval. The loss in this test is
stretched exponential and the bad-record bound can be an arbitrarily large power. -/
def Separate (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Protocol ↥S K) (step : ↥S × Fin m ≃ Fin K) (A D δ B d : ℝ) (L J R : ℕ) : Prop :=
  let q := signal i j S
  let μ := ν.toMeasure
  ∀ r, L ≤ r → r ≤ J → ∀ v, Valid P step A D R r v →
    (∃ (T : Trial N v) (bad : Record K → ℝ),
      P.total q μ (fun ξ σ => 1 - T.pass ξ σ) ≤ Real.exp (-(r:ℝ)^δ) ∧
      (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧ P.mean q μ bad ≤ (r:ℝ)^(-B) ∧
      Large i j ν P A L R r T bad) ∧ Small i j ν P A R r v d

theorem combine_bad {Ω V I : Type} [MeasurableSpace Ω] [Fintype I] {P : Protocol V K}
    {q : V → Ω → ℝ} {μ : Measure Ω} (hq : Regular q μ) {bad : I → Record K → ℝ}
    (hb : ∀ b ξ, bad b ξ = 0 ∨ bad b ξ = 1) :
    ∃ f : Record K → ℝ, (∀ ξ, f ξ = 0 ∨ f ξ = 1) ∧
      P.mean q μ f ≤ ∑ b, P.mean q μ (bad b) ∧ ∀ ξ, f ξ = 0 → ∀ b, bad b ξ = 0 := by
  classical
  let f (ξ : Record K) : ℝ := if ∀ b, bad b ξ = 0 then 0 else 1
  have hp (ξ) : f ξ ≤ ∑ b, bad b ξ := by
    dsimp [f]
    split
    · exact sum_nonneg fun b _ => by rcases hb b ξ with h | h <;> simp [h]
    · rename_i h
      obtain ⟨b,hb'⟩ := not_forall.mp h
      rw [← (hb b ξ).resolve_left hb']
      exact single_le_sum (f := fun b => bad b ξ)
        (fun b _ => by rcases hb b ξ with h | h <;> simp [h]) (mem_univ _)
  refine ⟨f,fun ξ => by unfold f; split <;> simp,?_,fun ξ h => by simpa [f] using h⟩
  simp_rw [P.mean_law]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun ξ _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hp ξ) (P.law_nonneg hq (fun _ _ => zero_le_one) ξ)

theorem collect {P : Protocol ↥(slab s w R) K} {step : ↥(slab s w R) × Fin m ≃ Fin K}
    {Y τ γ c C δ B d α β : ℝ}
    (h : Faces P (signal i j _) ν.toMeasure step R Y τ γ c C)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 < R)
    (hL : 288 ≤ L) (hs : Separate i j ν P step A D δ B d L J R)
    (ht : ∑ r ∈ Icc L J, (r:ℝ)^(A+2+D) * Real.exp (-(r:ℝ)^δ) ≤ α)
    (hb : ∑ r ∈ Icc L J, (r:ℝ)^(A+2+D) * (r:ℝ)^(-B) ≤ β) :
    ∃ (I : Type) (_ : Fintype I) (𝒯 : Test i j ν R L J A P I),
      Joint.Cover 𝒯 (A+2+D) α ∧ Cap.Static 𝒯 d β := by
  obtain ⟨I,_,⟨X⟩⟩ := schedule h hA hD hR hL J
  have h₀ (b) := hs _ (X.range b).1 (X.range b).2 _ (X.valid b)
  choose T bad ht₀ hi hb₀ hhi using fun b => (h₀ b).1
  have hq := (signal_amp hN hij (slab s w R)).regular ν.toMeasure
  obtain ⟨f,hf,hf',hz⟩ := combine_bad (P := P) hq hi
  refine ⟨I,inferInstance,X.test i j ν T,
    ⟨X.count,?_,X.cover⟩,⟨⟨f,hf,?_,fun ξ hξ b => hhi b ξ (hz ξ hξ b)⟩,?_⟩⟩
  · exact (X.sum_le (cost := fun r => Real.exp (-(r:ℝ)^δ)) ht₀ (fun _ => by positivity)).trans ht
  · exact hf'.trans ((X.sum_le (cost := fun r => (r:ℝ)^(-B)) hb₀ (fun _ => by positivity)).trans hb)
  · intro g hg b
    exact (h₀ b).2 (g K) (hg.measurable K) (hg.indicator K)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
