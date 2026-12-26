module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Region
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Separate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Past
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Rate

/-! Separate the positions from their reflections by a genuine empty strip. The
strip is used only to translate the reflected copy in the separation estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant
open Cumulant.Model (sites Param IsFace Apart kernel)
open Mirror.Merge (radius Reads Levels)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {p : ℤ} {P : Param} {l r k q : ℕ} {i : ι} {D : Finset ι}

/-- The base positions lie in a fixed strip ahead of the observed plane. -/
def Zone (M L : ℝ) (p : ℤ) (x : ι → Site) : Prop :=
  ∀ i, p + (⌊L/M⌋₊:ℤ) ≤ x i 0 ∧ x i 0 ≤ p + (⌈2*L⌉₊:ℤ)

def pairSite (p : ℤ) (x : ι → Site) : ι ⊕ ι → Site :=
  Sum.elim x (fun i => reflect p (x i))

variable [Fintype ι]

def front (ι : Type) [Fintype ι] : Finset (ι ⊕ ι) := univ.map (Function.Embedding.inl)

def group (ι : Type) [Fintype ι] : ι ⊕ ι → List (Finset (ι ⊕ ι)) :=
  Sum.elim (fun _ => [front ι]) (fun _ => [])

theorem Zone.region {M L : ℝ} (h : Zone M L p x) :
    Mirror.Merge.Region M L (pairSite p x) (group ι) := by
  refine ⟨fun i => ?_,fun i U hu => ?_,fun i U hu => ?_⟩
  · cases i <;> simp [group]
  · cases i with
    | inl i =>
      simp [group] at hu
      rw [hu]; exact mem_map.mpr ⟨i,mem_univ i,rfl⟩
    | inr i => simp [group] at hu
  cases i with
  | inr i => simp [group] at hu
  | inl i =>
    simp [group] at hu
    subst U
    refine ⟨subset_univ _,Normal.axis 0,.inl ⟨0,rfl⟩,2*p,2*(p+⌈2*L⌉₊),by omega,?_,?_⟩
    · intro j hj
      obtain ⟨a,_,rfl⟩ := mem_map.mp hj
      change 2*p ≤ 2*x a 0 ∧ 2*x a 0 ≤ _
      have := h a; omega
    · intro j hj
      cases j with
      | inl a =>
        exact absurd (mem_map.mpr ⟨a,mem_univ a,rfl⟩ : Sum.inl a ∈ front ι)
          (mem_sdiff.mp hj).2
      | inr a =>
        left
        change 2 * (2*p - x a 0) + 4*(0:ℕ) + (⌊L/M⌋₊:ℤ) ≤ 2*p
        have := h a
        omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
