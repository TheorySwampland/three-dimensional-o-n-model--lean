module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement.Agree
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut
import Mathlib.Tactic.FinCases

/-! Splitting the first of four holes into two gives a common change of records. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter ProbabilityTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code Records Omit)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)

variable {μ : FieldLaw 2}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {j : space μ →ₗᵢ[ℂ] H}

/-- An event that does not read one hole commutes with the algebra of that hole. -/
theorem Many.op_omit {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {h : ι → Set ℂ}
    (m : Many Ω M D j h) (l : ι) (S : Set (Code × (ι → Code))) (hS : MeasurableSet S) (ho : Omit l S) :
    m.e.U.conjStarAlgEquiv (Planar.Recovery.Plane.Arm.Product.cut
      (m.K.chart m.E m.measurable).law S hS) ∈ (M (h l)).commutant := by
  refine m.e.exterior l _ (fun k hk t ht => m.remote hk t ht) _ _ _ fun z x => ?_
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz,indicator_of_mem ((ho z x).mpr hz)]
  · rw [indicator_of_notMem hz,indicator_of_notMem (mt (ho z x).mp hz)]

/-- Five holes obtained from four by placing two smaller holes in the first one. -/
@[expose] def divide (h : Fin 4 → Set ℂ) (A B : Set ℂ) : Fin 5 → Set ℂ := ![A,B,h 1,h 2,h 3]

variable {h : Fin 4 → Set ℂ} {A B : Set ℂ}

private theorem divide_subset (hA : A ⊆ h 0) (hB : B ⊆ h 0) :
    (⋃ k, divide h A B k) ⊆ ⋃ k, h k := by
  refine iUnion_subset fun k => ?_
  fin_cases k
  · exact hA.trans (subset_iUnion h 0)
  · exact hB.trans (subset_iUnion h 0)
  · exact subset_iUnion h 1
  · exact subset_iUnion h 2
  · exact subset_iUnion h 3

private theorem outer_subset (hA : A ⊆ h 0) (hB : B ⊆ h 0) (i : Fin 4) (hi : i ≠ 0) (l : Fin 5)
    (hl : parts i = {l}) : others (divide h A B) l ⊆ others h i := by
  refine iUnion₂_subset fun k hk => ?_
  fin_cases i
  · exact (hi rfl).elim
  all_goals
    have hl' : _ = l := (Set.singleton_eq_singleton_iff.mp hl)
    subst hl'
    fin_cases k
    all_goals first
      | exact (hk rfl).elim
      | exact hA.trans (others_subset (by decide))
      | exact hB.trans (others_subset (by decide))
      | exact others_subset (h := h) (i := 1) (by decide)
      | exact others_subset (h := h) (i := 2) (by decide)
      | exact others_subset (h := h) (i := 3) (by decide)

private theorem inner_cover (hdis : Disjoint (closure A) (closure B)) :
    (closure (others h 0))ᶜ ⊆
      (closure (others (divide h A B) 0))ᶜ ∪ (closure (others (divide h A B) 1))ᶜ := by
  have hcase (C : Set ℂ) (l : Fin 5) (hC : ∀ k, k ≠ l → divide h A B k ⊆ C ∪ others h 0) :
      closure (others (divide h A B) l) ⊆ closure C ∪ closure (others h 0) := by
    rw [← closure_union]
    exact closure_mono (iUnion₂_subset hC)
  have h₀ : closure (others (divide h A B) 0) ⊆ closure B ∪ closure (others h 0) := by
    refine hcase B 0 fun k hk => ?_
    fin_cases k
    · exact (hk rfl).elim
    · exact subset_union_left
    · exact (others_subset (h := h) (i := 1) (by decide)).trans subset_union_right
    · exact (others_subset (h := h) (i := 2) (by decide)).trans subset_union_right
    · exact (others_subset (h := h) (i := 3) (by decide)).trans subset_union_right
  have h₁ : closure (others (divide h A B) 1) ⊆ closure A ∪ closure (others h 0) := by
    refine hcase A 1 fun k hk => ?_
    fin_cases k
    · exact subset_union_left
    · exact (hk rfl).elim
    · exact (others_subset (h := h) (i := 1) (by decide)).trans subset_union_right
    · exact (others_subset (h := h) (i := 2) (by decide)).trans subset_union_right
    · exact (others_subset (h := h) (i := 3) (by decide)).trans subset_union_right
  intro w hw
  by_cases hA' : w ∈ closure A
  · exact Or.inl fun hn => (h₀ hn).elim (disjoint_left.mp hdis hA') hw
  · exact Or.inr fun hn => (h₁ hn).elim hA' hw

/-- The four-hole codes are read from the five-hole codes. -/
theorem Many.exists_refine (m : Many Ω M D j h) (m' : Many Ω M D j (divide h A B)) (s : Sector Ω M D j)
    (hA : A ⊆ h 0) (hB : B ⊆ h 0) (hdis : Disjoint (closure A) (closure B)) :
    ∃ r : Records (m.K.chart m.E m.measurable) (m'.K.chart m'.E m'.measurable) parts,
      m.K.c =ᵐ[μ.toMeasure] r.base ∘ m'.K.c ∧ m.K.read =ᵐ[μ.toMeasure] r.map ∘ m'.K.read := by
  refine Frame.exists_records s m.K m'.K _ _ parts (closure_mono (divide_subset hA hB)) fun i => ?_
  by_cases hi : i = 0
  · subst i
    refine ⟨{0,1},by simp,by simp [parts],(inner_cover hdis).trans ?_⟩
    exact union_subset (subset_iUnion₂_of_subset 0 (by simp) Subset.rfl)
      (subset_iUnion₂_of_subset 1 (by simp) Subset.rfl)
  · obtain ⟨l,hl⟩ : ∃ l, parts i = {l} := by
      fin_cases i
      · exact (hi rfl).elim
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    refine ⟨{l},Finset.singleton_nonempty l,by simp [hl],?_⟩
    simp only [Finset.mem_singleton,iUnion_iUnion_eq_left]
    exact compl_subset_compl.mpr (closure_mono (outer_subset hA hB i hi l hl))

/-- Four-hole and five-hole charts give the same one-slot operators. -/
theorem Many.refine_sides (m : Many Ω M D j h) (m' : Many Ω M D j (divide h A B)) (s : Sector Ω M D j)
    (hopen : IsOpen (h 1)) (hne : (h 1).Nonempty) (hAo : IsOpen A) (hAn : A.Nonempty) (hA : A ⊆ h 0)
    (r : Records (m.K.chart m.E m.measurable) (m'.K.chart m'.E m'.measurable) parts)
    (hr : m.K.read =ᵐ[μ.toMeasure] r.map ∘ m'.K.read) : r.Sides m.e m'.e := by
  intro i t ht
  have hS : MeasurableSet ((fun z => ((r.map z).1,(r.map z).2 i)) ⁻¹' t) :=
    ((measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)).comp r.measurable_map) ht
  have h₁ := (m.restricts _ (measurable_slotEvent i ht)).marks s.vacuum
  have h₂ := (m'.restricts _ hS).marks s.vacuum
  have he : m.K.read ⁻¹' slotEvent i t =ᵐ[μ.toMeasure]
      m'.K.read ⁻¹' ((fun z => ((r.map z).1,(r.map z).2 i)) ⁻¹' t) := by
    filter_upwards [hr] with φ hφ
    change ((m.K.read φ).1,(m.K.read φ).2 i) ∈ t ↔
      ((r.map (m'.K.read φ)).1,(r.map (m'.K.read φ)).2 i) ∈ t
    rw [hφ]
    rfl
  have homit (l : Fin 5) (hl : l ∉ parts i) : Omit l ((fun z => ((r.map z).1,(r.map z).2 i)) ⁻¹' t) := by
    intro z x
    have hh : (r.map (Planar.Recovery.Plane.Arm.Product.redraw l z x)).2 i = (r.map z).2 i := by
      change r.slot i z.1 (fun k => Function.update z.2 l x k.val) = r.slot i z.1 (fun k => z.2 k.val)
      congr 1
      funext k
      exact Function.update_of_ne (fun hk => hl (by rw [← hk]; exact k.property)) _ _
    change ((r.map z).1,(r.map (Planar.Recovery.Plane.Arm.Product.redraw l z x)).2 i) ∈ t ↔ _
    rw [hh]
    rfl
  by_cases hi : i = 0
  · subst i
    exact s.unique hopen hne (m.remote (by decide) t ht)
      (m'.op_omit 2 _ hS (homit 2 (by simp [parts]))) he h₁ h₂
  · refine s.unique hAo hAn (anti (s.ambient.generated.mono hA) (m.remote hi t ht))
      (m'.op_omit 0 _ hS (homit 0 ?_)) he h₁ h₂
    fin_cases i
    · exact (hi rfl).elim
    all_goals simp [parts]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
