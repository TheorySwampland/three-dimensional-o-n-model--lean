module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Table

/-! Splitting the projected rank of the auxiliary positions between the two sides.
No small pair in this rank may cross the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset
open Module
open Cumulant.Count (Index position value_pair pair point)
open Table.Position (energy rankAt linear value)

variable {ι : Type} [Fintype ι] {x : ι → Site} {A : Finset ι} {t L : ℝ}

def coefficients (ι : Type) : Index ι → ι × Fin 3 → ℤ :=
  Cumulant.Count.rows (fun _ _ => False)

def constants (ι : Type) : Index ι → ℝ :=
  Cumulant.Count.offset (fun _ _ => False) 0

def space (x : ι → Site) (t : ℝ) : Submodule ℝ (ι × Fin 3 → ℝ) :=
  Submodule.span ℝ (linear (coefficients ι) '' {i | |value (coefficients ι) (constants ι) (position x) i| ≤ t})

/-- Every active row joins two centers in the same part of the cut. -/
def Closed (x : ι → Site) (t : ℝ) (A : Finset ι) : Prop :=
  ∀ i j a, |pair a (point (position x) i - point (position x) j)| ≤ t → (i ∈ A ↔ j ∈ A)

omit [Fintype ι] in
theorem Closed.mono (h : Closed x L A) (ht : t ≤ L) : Closed x t A :=
  fun i j a he => h i j a (he.trans ht)

theorem Closed.compl [DecidableEq ι] (h : Closed x t A) : Closed x t Aᶜ := by
  intro i j a he
  simpa only [mem_compl] using not_congr (h i j a he)

def cut (A : Finset ι) : (ι × Fin 3 → ℝ) →ₗ[ℝ] (↥A × Fin 3 → ℝ) where
  toFun v p := v (p.1,p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Closed.map_le (h : Closed x t A) :
    (space x t).map (cut A) ≤ space (fun i : ↥A => x i) t := by
  classical
  rw [space, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_,⟨r,hr,rfl⟩,rfl⟩
  cases r with
  | inl z =>
    obtain ⟨i,j,a⟩ := z
    change |value (coefficients ι) (constants ι) (position x) (.inl (i,j,a))| ≤ t at hr
    rw [coefficients, constants, value_pair] at hr
    have he := h i j a hr
    by_cases hi : i ∈ A
    · have hj := he.1 hi
      refine Submodule.subset_span ⟨.inl (⟨i,hi⟩,⟨j,hj⟩,a), ?_, ?_⟩
      · change |value _ _ _ _| ≤ _
        rw [coefficients, constants, value_pair]
        exact hr
      · funext p
        simp [linear, cut, coefficients, Cumulant.Count.rows, Subtype.ext_iff]
    · have hj := mt he.2 hi
      have hz : cut A (linear (coefficients ι) (.inl (i,j,a))) = 0 := by
        funext p
        have hi' : p.1.1 ≠ i := fun e => hi (e ▸ p.1.2)
        have hj' : p.1.1 ≠ j := fun e => hj (e ▸ p.1.2)
        simp [cut, linear, coefficients, Cumulant.Count.rows, hi', hj']
      rw [hz]
      exact Submodule.zero_mem _
  | inr z =>
    have hz : linear (coefficients ι) (.inr z) = 0 := by
      funext p
      simp [linear, coefficients, Cumulant.Count.rows]
    rw [hz, map_zero]
    exact Submodule.zero_mem _

/-- Restricting a vector of active rows yields a vector in the restricted row space. -/
def Closed.restrict (h : Closed x t A) : space x t →ₗ[ℝ] space (fun i : ↥A => x i) t :=
  (cut A |>.domRestrict (space x t)).codRestrict _ fun v =>
    h.map_le (Submodule.mem_map_of_mem v.2)

theorem Closed.rank_le [DecidableEq ι] (h : Closed x t A) :
    finrank ℝ (space x t) ≤ finrank ℝ (space (fun i : ↥A => x i) t) +
      finrank ℝ (space (fun i : ↥(Aᶜ) => x i) t) := by
  rw [← Module.finrank_prod]
  refine LinearMap.finrank_le_finrank_of_injective (f := h.restrict.prod h.compl.restrict) ?_
  intro v w he
  refine Subtype.ext (funext fun p => ?_)
  by_cases hp : p.1 ∈ A
  · exact congrFun (congrArg Subtype.val (congrArg Prod.fst he)) (⟨p.1,hp⟩,p.2)
  · exact congrFun (congrArg Subtype.val (congrArg Prod.snd he)) (⟨p.1,mem_compl.2 hp⟩,p.2)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
