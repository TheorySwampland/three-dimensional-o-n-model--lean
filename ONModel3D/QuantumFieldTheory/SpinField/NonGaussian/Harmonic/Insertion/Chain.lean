module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Point

/-! Iterate midpoint insertion on every ordered word with the critical chart geometry. All powers use the same component and the same physical spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical.Rotation (Positive Spaced Start prepend mirrorPair chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (insertionPointCenters)
open Half (Side Space gram axis)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}
    {i : Fin 3} {x : Config 2 k} {y : Config 2 l} {t : ℝ}

variable [f.NeBot] (h : Limit.Joint ν η f v)
open Critical.Rotation (chainLabels_zero chainLabels_succ centers_zero centers_succ
  prepend_zero prepend_succ)

def chain (j : Tag) (t : ℝ) (u : Start 4 i) (n : ℕ) : Space h i :=
  vector h i (chainLabels j n u.labels)
    (insertionPointCenters i t n u.positions)

theorem chain_zero (j : Tag) (t : ℝ) (u : Start 4 i) :
    chain h j t u 0 = vector h i u.labels u.positions :=
  cast_vector h (Nat.zero_add _) (chainLabels_zero j u.labels) (centers_zero i t u.positions)

theorem chain_succ (j : Tag) (t : ℝ) (u : Start 4 i) (n : ℕ) :
    chain h j t u (n+1) =
      vector h i (Fin.cons j (chainLabels j n u.labels))
        (prepend i t (insertionPointCenters i t n u.positions)) :=
  cast_vector h (Nat.succ_add n _) (chainLabels_succ j n u.labels) (centers_succ i t n u.positions)

theorem chain_one (j : Tag) (t : ℝ) (u : Start 4 i) :
    chain h j t u 1 = vector h i (Fin.cons j u.labels) (prepend i t u.positions) := by
  rw [chain_succ h j t u 0]
  let e := congrArg Nat.succ (Nat.zero_add u.length)
  have hs (a : Fin (0+u.length)) : a.succ.cast e = (a.cast (Nat.zero_add u.length)).succ :=
    Fin.ext rfl
  have hz : (0 : Fin (0+u.length+1)).cast e = 0 := Fin.ext rfl
  apply cast_vector h e
  · intro p
    refine Fin.cases ?_ (fun a => ?_) p
    · rw [hz,Fin.cons_zero,Fin.cons_zero]
    · rw [hs,Fin.cons_succ,Fin.cons_succ,chainLabels_zero]
  · intro p
    refine Fin.cases ?_ (fun a => ?_) p
    · rw [hz,prepend_zero,prepend_zero]
    · rw [hs,prepend_succ,prepend_succ,centers_zero]

theorem chain_symmetric (j : Tag) (ht : 0 < t)
    (u v : Start 4 i) (n m : ℕ) :
    ⟪chain h j t u (n+1),chain h j t v m⟫_ℂ =
      ⟪chain h j t u n,chain h j t v (m+1)⟫_ℂ := by
  rw [chain_succ h,chain_succ h]
  exact symmetric h _ _ j ht (u.positive.chain ht n) (v.positive.chain ht m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion
end
