module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample.Exchange

/-! One insertion coordinate at each selected label, with zero padding of the marks preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample

open Finset

variable {ι Λ α : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
  {U : ι → Finset Mark} {C W : ι → Mark → ℝ} {D : Finset ι} {e : Λ ↪ ι}
  {z : ι → Mark} {u : Λ → α}

/-- The fixed mark and the independent choice at each selected coordinate. -/
structure Chart (Λ α : Type) where
  nodes : Λ → Finset α
  pin : Λ → Mark → Mark
  read : Λ → Mark → α
  move : Λ → Mark → α → Mark
  weight : Λ → Mark → α → ℝ

namespace Chart

/-- Local inverse and support properties for the change of variables on marks. -/
structure Valid (Q : Chart Λ α) (e : Λ ↪ ι) (D : Finset ι) (U : ι → Finset Mark)
    (C W : ι → Mark → ℝ) : Prop where
  inside : ∀ l, e l ∈ D
  aside : ∀ i ∈ D, i ∉ univ.map e → C i = W i
  forward : ∀ l, ∀ y ∈ U (e l), C (e l) y ≠ 0 →
    Q.pin l y ∈ U (e l) ∧ Q.pin l (Q.pin l y) = Q.pin l y ∧ Q.read l y ∈ Q.nodes l ∧
      Q.move l (Q.pin l y) (Q.read l y) = y
  reverse : ∀ l, ∀ y ∈ U (e l), Q.pin l y = y → ∀ x ∈ Q.nodes l, Q.weight l y x ≠ 0 →
    Q.move l y x ∈ U (e l) ∧ Q.pin l (Q.move l y x) = y ∧ Q.read l (Q.move l y x) = x
  factor : ∀ l, ∀ y ∈ U (e l), Q.pin l y = y → ∀ x ∈ Q.nodes l,
    C (e l) (Q.move l y x) = W (e l) y * Q.weight l y x

variable (Q : Chart Λ α) (e : Λ ↪ ι)

def reset (z : ι → Mark) : ι → Mark := Function.extend e (fun l => Q.pin l (z (e l))) z

def choose (z : ι → Mark) (l : Λ) := Q.read l (z (e l))

def draw (z : ι → Mark) (u : Λ → α) : ι → Mark :=
  Function.extend e (fun l => Q.move l (z (e l)) (u l)) z

def coeff (z : ι → Mark) (u : Λ → α) := ∏ l, Q.weight l (z (e l)) (u l)

open scoped Classical in
def bases (U : ι → Finset Mark) (D : Finset ι) :=
  (sample U D).filter fun z => ∀ l, Q.pin l (z (e l)) = z (e l)

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ] in
theorem reset_at (z : ι → Mark) (l : Λ) : Q.reset e z (e l) = Q.pin l (z (e l)) :=
  e.injective.extend_apply _ _ _

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ] in
theorem draw_at (z : ι → Mark) (u : Λ → α) (l : Λ) :
    Q.draw e z u (e l) = Q.move l (z (e l)) (u l) := e.injective.extend_apply _ _ _

omit [Fintype ι] [DecidableEq ι] [DecidableEq Λ] in
theorem reset_away (z : ι → Mark) {i : ι} (hi : i ∉ univ.map e) :
    Q.reset e z i = z i :=
  Function.extend_apply' _ _ _ fun ⟨l,hl⟩ => hi (mem_map.2 ⟨l,mem_univ _,hl⟩)

omit [Fintype ι] [DecidableEq ι] [DecidableEq Λ] in
theorem draw_away (z : ι → Mark) (u : Λ → α) {i : ι} (hi : i ∉ univ.map e) :
    Q.draw e z u i = z i :=
  Function.extend_apply' _ _ _ fun ⟨l,hl⟩ => hi (mem_map.2 ⟨l,mem_univ _,hl⟩)

variable {Q e}

omit [DecidableEq Λ] in
theorem mem_bases : z ∈ Q.bases e U D ↔ z ∈ sample U D ∧ ∀ l, Q.pin l (z (e l)) = z (e l) :=
  mem_filter

omit [Fintype ι] [DecidableEq ι] [DecidableEq Λ] in
theorem Valid.sub (h : Q.Valid e D U C W) : univ.map e ⊆ D := by
  intro i hi
  obtain ⟨l,_,rfl⟩ := mem_map.1 hi
  exact h.inside l

omit [DecidableEq Λ] in
theorem Valid.mem_change (h : Q.Valid e D U C W) (hz : z ∈ sample U D) {y : ι → Mark}
    (he : ∀ l, y (e l) ∈ U (e l)) (hf : ∀ i ∉ univ.map e, y i = z i) :
    y ∈ sample U D := by
  rw [mem_sample]
  constructor
  · intro i hi
    by_cases he' : i ∈ univ.map e
    · obtain ⟨l,_,rfl⟩ := mem_map.1 he'
      exact he l
    · rw [hf _ he']
      exact (mem_sample.1 hz).1 _ hi
  · intro i hi
    exact (hf i (mt (fun h' => h.sub h') hi)).trans ((mem_sample.1 hz).2 _ hi)

end Chart

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample
end
