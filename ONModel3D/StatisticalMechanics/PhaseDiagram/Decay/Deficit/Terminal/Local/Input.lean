module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Subspace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Collect
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Jensen

/-! The joint local conclusion on a short interval, including the empty interval
before any report. Both static estimates use the same test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace

variable {N : ℕ+} {S : Finset Site} {K m L R r : ℕ} {A D δ B d : ℝ}
  {P : Protocol ↥S K} {step : ↥S × Fin m ≃ Fin K}
  {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The initial cutoff 0 and the cutoff at the current mirror are both allowed. -/
def Stable (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (P : Protocol ↥S K)
    (A : ℝ) (L R r : ℕ) (p : ℤ) (a b : ℕ) (ζ : Record K → SpinConfiguration N → ℝ)
    (ξ : Record K) : Prop :=
  let q := signal i j S
  let Q := scaled i j ν R S
  ∀ l, a ≤ l → l ≤ b → ∀ h, Density P q ν.toMeasure l ξ ζ h →
    let H := denseMean P q ν.toMeasure l ξ h
    let F := passing P q ν.toMeasure l ξ ζ
    ∀ p₀, p₀ ≤ max 0 p → LowSmall H Q p₀ R r A →
      Power A L R r p Q H F ∧ Opening A L R r p Q H F

/-- The low moment is needed only at the right endpoint after a report. -/
def Local (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (P : Protocol ↥S K)
    (A δ B d : ℝ) (L R r : ℕ) (p : ℤ) (a b : ℕ) : Prop :=
  let q := signal i j S
  ∃ ζ : Record K → SpinConfiguration N → ℝ,
    (∀ ξ σ, ζ ξ σ = 0 ∨ ζ ξ σ = 1) ∧ (∀ ξ, Measurable[past N p] (ζ ξ)) ∧
    (∀ σ, Known b fun ξ => ζ ξ σ) ∧
    P.total q ν.toMeasure (fun ξ σ => 1 - ζ ξ σ) ≤ Real.exp (-(r:ℝ)^δ) ∧
    Outside P q ν.toMeasure ((r:ℝ)^(-B)) (Stable i j ν P A L R r p a b ζ) ∧
    ∀ v : Interval K, p = v.1 → b = v.2.2.val+1 → Small i j ν P A R r v d

theorem Valid.segment {v : Interval K} (hv : Valid P step A D R r v) :
    Short P step D R r v.1 v.2.1.val (v.2.2.val+1) :=
  ⟨fun k hk => hv.behind k (Fin.le_def.mpr (Nat.le_of_lt_succ hk)),
    .inr ⟨_,_,rfl,rfl,hv.le,hv.short⟩⟩

theorem Local.interval {v : Interval K}
    (h : Local i j ν P A δ B d L R r v.1 v.2.1.val (v.2.2.val+1)) :
    (∃ (T : Trial N v) (bad : Record K → ℝ),
      P.total (signal i j _) ν.toMeasure (fun ξ σ => 1 - T.pass ξ σ) ≤ Real.exp (-(r:ℝ)^δ) ∧
      (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧ P.mean (signal i j _) ν.toMeasure bad ≤ (r:ℝ)^(-B) ∧
      Large i j ν P A L R r T bad) ∧ Small i j ν P A R r v d := by
  obtain ⟨ζ,hi,hm,hk,ht,⟨bad,hb,hl,hg⟩,hs⟩ := h
  refine ⟨⟨⟨ζ,hi,hm,hk⟩,bad,ht,hb,hl,?_⟩,hs v rfl rfl⟩
  intro ξ hξ l h₁ h₂ f hf H hlow
  exact (hg ξ hξ l h₁ h₂ f hf v.1 (le_max_right _ _) hlow).1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
