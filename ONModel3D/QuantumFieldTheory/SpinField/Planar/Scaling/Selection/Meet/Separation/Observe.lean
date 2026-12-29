module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Record

/-! The true observation has the same finite sum formula as the
experiment on the spin lattice. No conditional probability of an
entire growing word occurs in a denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation

open MeasureTheory ProbabilityTheory
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A H U : Type} {r m n N : ℕ}

theorem glued (hn : n ≤ N) (x : Site → H) (h : Word (Word H r) n)
    (v : Outside (Word H r) n N) :
    history r N x = glue n N h v ↔
      history r n x = h ∧ extra n (history r N x) = v := by
  rw [← restrict_history (r := r) hn x]
  constructor
  · intro he
    rw [he,extract_glue hn,extra_glue]
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact (glue_extract hn _).symm

def near (hm : m ≤ n) (x : Word (Word H r) m → U)
    (p : (Site → H) × (Site → A)) := x (extract hm (history r n p.1))

variable [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
    [MeasurableSpace U] (hm : m ≤ n) (x : Word (Word H r) m → U)

theorem measurable_near : Measurable (near (A := A) hm x) :=
  (measurable_of_finite (x ∘ extract hm)).comp ((measurable_history _ _).comp measurable_fst)

variable [Fintype A] [MeasurableSingletonClass A] [MeasurableSingletonClass U]
    (K : Site → Word H r → Law A) (q : Measure (Site → H)) [IsProbabilityMeasure q]

theorem observed_atom (hn : n ≤ N) (y : Word A n) (u : U)
    (y' : Word A n) (v : Outside (Word H r) n N) :
    (observed (pair K q) (near hm x) (remote r n N) (word n Prod.snd)).real {(y,u,y',v)} =
      ({y} : Set (Word A n)).indicator 1 y' *
        ∑ h, origin q (glue n N h v) * (transition K h).mass y *
          ({u} : Set U).indicator 1 (x (extract hm h)) := by
  rw [observed,map_measureReal_apply
    ((word_measurable n measurable_snd).prodMk ((measurable_near hm x).prodMk
      (measurable_remote r n N))) (measurableSet_singleton _),
    split_event ((measurable_history (H := H) r n).comp measurable_fst),Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have he : {p : (Site → H) × (Site → A) | history r n p.1 = h ∧
      (word n Prod.snd p,near hm x p,remote r n N p) = (y,u,y',v)} =
      {p | history r N p.1 = glue n N h v ∧ word n Prod.snd p = y ∧
        y' = y ∧ x (extract hm h) = u} := by
    ext p
    simp only [Set.mem_ofPred_eq,remote,near,Prod.mk.injEq,glued hn]
    constructor
    · rintro ⟨hi,h₁,h₂,h₃,h₄⟩
      exact ⟨⟨hi,h₄⟩,h₁,h₃.symm.trans h₁,hi ▸ h₂⟩
    rintro ⟨⟨hi,h₄⟩,h₁,rfl,h₂⟩
    exact ⟨hi,h₁,hi.symm ▸ h₂,h₁,h₄⟩
  refine (congrArg (pair K q).real he).trans ?_
  by_cases hy : y' = y
  · by_cases hu : x (extract hm h) = u
    · simpa [hy,hu,extract_glue hn] using joint_mass K q hn (glue n N h v) y
    simp [hu]
  simp [hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation
