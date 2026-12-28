module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Limit

/-! Determine the exact detector columns of the ordered multilinear expansions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor coeff_taylor letter counts)
open scoped Classical Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : Type*} {l : Filter σ} {b : Basis ι ℝ X}
    {u : ℤ → Reference.Expansion σ A X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}


open Finset
open FormalMultilinearSeries (id_apply_one id_apply_of_one_lt)

/-- The ordered-word convention for the degree-one identity has no
symmetrization factor. All other positive degrees vanish. -/
theorem identity (b : Basis ι ℝ X) (i : ι) {d : ι →₀ ℕ} {k : ℕ}
    (hd : d.degree = k) (hk : 0 < k) :
    (∑ w : Fin k → ι with counts w = d,
      b.repr (FormalMultilinearSeries.id ℝ X 0 k
        (b.equivFunL.symm.toContinuousLinearMap ∘ letter w)) i) =
      coeff d (MvPowerSeries.X i : MvPowerSeries ι ℝ) := by
  rw [coeff_X]
  by_cases hk' : k = 1
  · rw [hk']
    have he (w : Fin 1 → ι) : b.repr (FormalMultilinearSeries.id ℝ X 0 1
        (b.equivFunL.symm.toContinuousLinearMap ∘ letter w)) i = (Pi.single (w 0) 1 : ι → ℝ) i := by
      rw [id_apply_one]
      change b.equivFunL (b.equivFunL.symm (letter w 0)) i = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    simp only [he,sum_filter]
    rw [sum_eq_single (fun _ => i)]
    · simp [counts,eq_comm]
    · intro w _ hw
      have hi : i ≠ w 0 := fun h => hw (funext fun j => by
        rw [Subsingleton.elim j 0,h])
      simp [Pi.single_eq_of_ne hi]
    exact fun h => (h (mem_univ _)).elim
  have h : d ≠ Finsupp.single i 1 := by
    intro h
    rw [h,Finsupp.degree_single] at hd
    exact hk' hd.symm
  simp only [id_apply_of_one_lt ℝ X 0 (show 1 < k by omega),_root_.zero_apply,
    map_zero,Finsupp.zero_apply,sum_const_zero,ite_eq_right h]

variable [Fintype A]

theorem measured (b : Basis ι ℝ X) (D : Detector A X) (u : ℤ → Reference.Expansion σ A X)
    (s : σ) (j : ℤ) (i : ι) (d : ι →₀ ℕ) :
    coeff d (Letter.column b D _ (series b u s j) i) =
      ∑ w : Fin d.degree → ι with counts w = d,
        b.repr (D.series (u j) s d.degree (b.equivFunL.symm.toContinuousLinearMap ∘ letter w)) i := by
  simp only [Letter.column_apply,map_sum,show algebraMap ℝ (MvPowerSeries ι ℝ) = C from rfl,coeff_mul_C,series,
    coeff_taylor _ (d := d) rfl,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [Detector.series,_root_.sum_apply,map_sum,Finsupp.finsetSum_apply]
  refine sum_congr rfl fun x _ => ?_
  let v := b.equivFunL.symm.toContinuousLinearMap ∘ letter w
  change u j D.sites x s _ v * _ = b.repr (u j D.sites x s _ v • D.test x) i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
