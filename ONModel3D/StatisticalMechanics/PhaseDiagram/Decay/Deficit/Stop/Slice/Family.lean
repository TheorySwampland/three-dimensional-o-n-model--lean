module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Miss

/-! Cuts shared by all tests of the same order. Keeping the orders separate avoids any
factor depending on the top order for the lower rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Endpoint Report
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m r : ℕ} {A s w Y τ γ C c v d e : ℝ} {I : Type} [Fintype I]

open Ladder (Walk)
open Ladder.Walk (Entry)
open Ladder.Insert (Scale)

variable {S : Finset Site} {P : Protocol ↥S K} (𝒯 : Test i j ν R L J A P I)

def tests (r : ℕ) : Finset I := {b : I | 𝒯.order b = r}

def mesh (m r : ℕ) : Mesh K :=
  ⟨((tests 𝒯 r).image (fun b => (𝒯.start b).val) ∪
    (tests 𝒯 r).image (fun b => (𝒯.stop b).val)) ∪
    if r = J then fine P.site m J else ∅⟩

def edge := univ.image 𝒯.stop

/-- The intervals are indexed by the order and their left end. -/
abbrev Index (m : ℕ) := (r : ↥(Icc L J)) × (mesh 𝒯 m r.val).Index

def lo (a : Index 𝒯 m) : ℕ := a.2.val

def hi (a : Index 𝒯 m) : ℕ := (mesh 𝒯 m a.1.val).next a.2

def usable (a : Index 𝒯 m) (b : I) : Prop :=
  𝒯.order b = a.1.val ∧ (𝒯.start b).val ≤ lo 𝒯 a ∧ hi 𝒯 a ≤ (𝒯.stop b).val

/-- In a segment, restrict to rows for which one test shelters both endpoints. -/
def select (a : Index 𝒯 m) : Set (Entry ↥S) :=
  {x | x.1 = a.1.val ∧ ∃ b, usable 𝒯 a b ∧ Group A R (𝒯.mirror b) x.2}

theorem ordered (a : Index 𝒯 m) :
    lo 𝒯 a < hi 𝒯 a ∧ hi 𝒯 a ≤ K := ⟨Mesh.below _ _,Mesh.ends _ _⟩

theorem unique (a a' : Index 𝒯 m) (k : ℕ) (h : a.1.val = a'.1.val)
    (h₁ : lo 𝒯 a ≤ k) (h₂ : k < hi 𝒯 a) (h₃ : lo 𝒯 a' ≤ k) (h₄ : k < hi 𝒯 a') : a = a' := by
  rcases a with ⟨r,b⟩
  rcases a' with ⟨r',b'⟩
  have h' : r = r' := Subtype.ext h
  subst r'
  exact congrArg (Sigma.mk r) ((mesh 𝒯 m r.val).single b b' h₁ h₂ h₃ h₄)

theorem usable_of_step (k : Fin K) (hk : k ∉ edge 𝒯)
    (b : I) (hs : 𝒯.start b ≤ k) (ht : k ≤ 𝒯.stop b) :
    ∃ a : Index 𝒯 m, (lo 𝒯 a ≤ k.val ∧ k.val < hi 𝒯 a) ∧ usable 𝒯 a b := by
  let r : ↥(Icc L J) := ⟨𝒯.order b,mem_Icc.mpr (𝒯.range b)⟩
  let M := mesh 𝒯 m r.val
  obtain ⟨i,hl,hu⟩ := M.covered k
  have hb : b ∈ tests 𝒯 r.val := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have he : k < 𝒯.stop b := ht.lt_of_ne fun h => hk (h.symm ▸ mem_image_of_mem _ (mem_univ b))
  refine ⟨⟨r,i⟩,⟨hl,hu⟩,rfl,M.lower i ((Fin.le_def.mp hs).trans_lt hu) ?_,
    M.upper i (hl.trans_lt he) ?_⟩
  · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem (fun b => (𝒯.start b).val) hb))
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun b => (𝒯.stop b).val) hb))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
