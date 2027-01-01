module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Fusion

/-! Factor a multilinear jet through independent finite choices in each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset
open Magnetic.Germ (sample specialize formal)
open scoped Classical Matrix

variable {ι I J X : Type} {M n : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

theorem vector_blend [Fintype I] [Fintype J] (c : I → Jet ℂ n)
    (d : J → Jet ℂ n) (x : I → J → X) :
    vector c (fun i => blend d (x i)) =
      blend (fun ij : I × J => c ij.1 * d ij.2) (fun ij => x ij.1 ij.2) := by
  funext l
  simp only [vector,blend,Finset.smul_sum,smul_smul,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • x i j) ?_
  conv_rhs => rhs; rhs; rw [← assemble (d j)]
  simp only [mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun r _ => mul_comm _ _

theorem multiply_vector {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)
    (c : ∀ i, ι i → Jet ℂ n) (x : ∀ i, ι i → Values n X) :
    Local.multiply n f (fun i => vector (c i) (x i)) =
      vector (fun t : ∀ i, ι i => ∏ i, c i (t i))
        (fun t => Local.multiply n f (fun i => x i (t i))) := by
  let d := fun (i : Fin k) (j : ι i × Index n) => c i j.1 * basis n j.2
  let y := fun (i : Fin k) (j : ι i × Index n) => x i j.1 j.2
  have he (i) : vector (c i) (x i) = blend (d i) (y i) := blend_vector _ _
  simp_rw [he]
  rw [multiply_blend f d y]
  have hh (t : ∀ i, ι i) : Local.multiply n f (fun i => x i (t i)) =
      blend Local.factor (fun σ : Fin k → Index n => f (fun i => x i (t i) (σ i))) := rfl
  simp_rw [hh]
  rw [vector_blend]
  funext l
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ ι (fun _ => Index n)) _ _ fun σ => ?_
  dsimp only [d]
  rw [Finset.prod_mul_distrib]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
