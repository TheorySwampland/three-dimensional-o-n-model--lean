module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Geometry

/-! Averaging tangential rows after charging one normal coordinate per ordinary label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset Module Table.Rank
open Cumulant.Count (along point position)

variable {ι : Type} [DecidableEq ι] {i j k : ι} {x : ι → Site} {Y V X : ℝ}
  {E : Finset ι} {c : Fin 3}

open Table.Position
open Cumulant.Count (kill kill_rank rows offset value_pair value_first Index)

def normal (ι : Type) (_ : Fin 2) (_ : ι) : Prop := True

def read (ι : Type) : (ι × Fin 3 → ℝ) →ₗ[ℝ] (ι → Fin 3 → ℝ) where
  toFun w a c := w (a,c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def row (E : Finset ι) (i j : ι) (c : Fin 3) : ι → Fin 3 → ℝ :=
  read ι (kill E (linear (rows (normal ι)) (.inl (i,j,along c))))

def edges (x : ι → Site) (E : Finset ι) (V : ℝ) (i j : ι) : Set (ι → Fin 3 → ℝ) :=
  {w | ∃ c, gap x i j c ≤ V ∧ row E i j c = w}

theorem edges_zero (i j) (w' : ι → Fin 3 → ℝ) (hw : w' ∈ edges x E V i j)
    (k : ι) (h : k ≠ i) (h' : k ≠ j) : w' k = 0 := by
  obtain ⟨c,_,rfl⟩ := hw
  funext b
  simp [row,read,kill,linear,rows,h,h']

theorem edges_hit (hi : i ∉ E) (hj : j ≠ i) (h : gap x i j c ≤ V) :
    Hit (edges x E V) i j c := by
  refine ⟨_,⟨c,h,rfl⟩,?_⟩
  funext b
  have e : direction (along c) 0 = 0 := by fin_cases c <;> simp [direction,integer,along]
  by_cases hb : b = 0
  · subst b
    simp [row,read,kill,e]
  simp [row,read,kill,hi,hb,linear,rows,Ne.symm hj,direction]

variable [Fintype ι]

def level (x : ι → Site) (V : ℝ) :=
  rankAt (rows (normal ι)) (offset (normal ι) 0) (position x) V

theorem space (hn : ∀ i ∉ E, |(x i 0:ℝ)| ≤ V) :
    #Eᶜ + finrank ℝ (inside (edges x E V) univ) ≤ level x V := by
  let S := Submodule.span ℝ (linear (rows (normal ι)) ''
    {k | |value (rows (normal ι)) (offset (normal ι) 0) (position x) k| ≤ V})
  have h₁ : #Eᶜ + finrank ℝ (S.map (kill E)) ≤ level x V := by
    refine kill_rank E S fun i hi => Submodule.subset_span ⟨.inr (0,i),?_,?_⟩
    · change |value _ _ _ _| ≤ V
      rw [value_first (show normal ι 0 i from trivial)]
      simpa [position] using hn i hi
    funext p
    simp only [linear,rows,normal,true_and,Pi.single_apply]
    split_ifs <;> simp
  refine (Nat.add_le_add_left ?_ _).trans h₁
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (read ι) _)
  rw [inside,Submodule.span_le]
  rintro w' ⟨i,_,j,_,c,hc,rfl⟩
  refine Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨.inl (i,j,along c),?_,rfl⟩))
  change |value _ _ _ _| ≤ V
  rw [value_pair,Cumulant.Count.pair_sub]
  exact hc

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
