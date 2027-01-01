module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Fan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Head

/-! A packed cylinder occupies one head slot next to a disjoint tuple of single letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset
open Magnetic.Germ (sample specialize formal)
open scoped Classical Matrix

variable {ι I J X : Type} {M n : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]


open StatisticalMechanics (move)
variable {Y A : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {D E : Finset Site} {y : Site}

def gather (g : (Fin D.card → X) → X) :
    ∀ i : Fin (k+1), (Fin (sizes D.card i) → X) → X :=
  Fin.cases g (fun _ x => x (0 : Fin 1))

theorem head_fusion [Fintype A] (h : Disjoint E (StatisticalMechanics.move y D)) (u : Fin k ≃ ↥E)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => X) Y)
    (g : (Fin D.card → X) → X) (r : (Fin (E ∪ StatisticalMechanics.move y D).card → X) → Y)
    (T W : Values n (Y →L[ℝ] ℝ)) (U : A → Values n X)
    (q : Letter.Pattern A → Jet ℂ n) (H : (↥D → A) → Jet ℂ n) (z : ↥E → A)
    (hr : ∀ t, pair W (Local.multiply n r
      (fun i => U (t ((E ∪ StatisticalMechanics.move y D).equivFin.symm i)))) = q ⟨E ∪ StatisticalMechanics.move y D,t⟩)
    (he : ∀ x : Fin (E ∪ StatisticalMechanics.move y D).card → X,
      scalar T (f (fun i => gather (D := D) g i (fun j => x (order h u ⟨i,j⟩)))) =
        scalar W (r x)) :
    pair T (Local.multiply n f (Fin.cons
      (vector H (fun t => Local.multiply n g (fun i => U (t (D.equivFin.symm i)))))
      (fun i => U (z (u i))))) = insertAt q H y ⟨E,z⟩ := by
  rw [head_vector,pair_vector,insert_disjoint h]
  refine sum_congr rfl fun w _ => congrArg (H w * ·) ?_
  let x := fun i => U (joined h w z ((E ∪ StatisticalMechanics.move y D).equivFin.symm i))
  refine Eq.trans ?_ ((fusion (order h u) f (gather (D := D) g) r T W x he).trans (hr _))
  refine congrArg (fun a => pair T (Local.multiply n f a)) (funext fun i => ?_)
  cases i using Fin.cases with
  | zero =>
    change Local.multiply n g _ = Local.multiply n g
      (fun j => U (joined h w z (loc h u 0 j)))
    simp only [loc_zero,joined_left]
  | succ i =>
    change U (z (u i)) = Local.multiply n (fun a : Fin 1 → X => a 0)
      (fun j => U (joined h w z (loc h u i.succ j)))
    simp only [loc_succ,joined_right,multiply_one]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
