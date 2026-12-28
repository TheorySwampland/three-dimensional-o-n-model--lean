module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Word

/-! Read the force and its first derivatives from the original
finite pattern arrays and their exact stochastic update. The
stationary quotient is taken only after differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read origin residue)
open scoped Classical

variable {A ι E : Type} [Fintype A] {c : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Channel c A) (b : Basis ι ℝ E) (D : Detector A E)
    (p : Pattern A → MvPowerSeries ι ℝ)

def force : ι → MvPowerSeries ι ℝ :=
  column b D _ (update K _ p) - column b D _ p

def variation (j : ι) : Pattern A → MvPowerSeries ι ℝ :=
  fun x => pderiv j (p x)

theorem update_variation (j : ι) :
    variation (update K _ p) j = update K _ (variation p j) := by
  funext x
  simp only [variation,update_apply,map_sum,Derivation.leibniz,Derivation.map_algebraMap,
    smul_eq_mul,mul_zero,zero_add]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem column_variation (j i : ι) :
    pderiv j (column b D _ p i) = column b D _ (variation p j) i := by
  simp only [variation,column_apply,map_sum,Derivation.leibniz,Derivation.map_algebraMap,
    smul_eq_mul,mul_zero,zero_add]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem force_variation (i j : ι) :
    pderiv j (force K b D p i) = force K b D (variation p j) i := by
  rw [force,Pi.sub_apply,map_sub,column_variation,column_variation,update_variation]
  rfl

theorem force_zero_of_fixed (h : update K ℝ (origin ι ∘ p) = origin ι ∘ p) (i : ι) :
    constantCoeff (force K b D p i) = 0 := by
  change origin ι (force K b D p i) = 0
  rw [force,Pi.sub_apply,map_sub]
  change (origin ι ∘ column b D _ (update K _ p)) i - (origin ι ∘ column b D _ p) i = 0
  rw [column_map,column_map,update_map,h,sub_self]

theorem force_zero [MeasurableSpace A] [MeasurableSingletonClass A] (q : Letters A)
    (he : ∀ x, constantCoeff (p x) = frequency q x) (hq : K.push q = q) (i : ι) :
    constantCoeff (force K b D p i) = 0 :=
  force_zero_of_fixed K b D p (by
    rw [show origin ι ∘ p = frequency q from funext he]
    exact update_fixed _ hq) i

theorem force_flat (h : ∀ j, update K ℝ (origin ι ∘ variation p j) =
    origin ι ∘ variation p j) (i j : ι) :
    constantCoeff (pderiv j (force K b D p i)) = 0 := by
  rw [force_variation]
  exact force_zero_of_fixed K b D _ (h j) i

theorem column_reading (i : ι) :
    complexSeries ι (column b D _ p i) =
      Residue.Fixed.reading b D (fun v => complexSeries ι (p ⟨D.sites,v⟩)) i := by
  rw [column_apply,Residue.Fixed.reading,map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul]
  change _ * MvPowerSeries.map (algebraMap ℝ ℂ) (C _) = _
  rw [map_C]
  rfl

theorem force_reading :
    (fun i => complexSeries ι (force K b D p i)) =
      Residue.Fixed.reading b (D.pull K) (fun v => complexSeries ι (p ⟨K.support D.sites,v⟩)) -
      Residue.Fixed.reading b D (fun v => complexSeries ι (p ⟨D.sites,v⟩)) := by
  funext i
  rw [force,Pi.sub_apply,← column_pull,map_sub,column_reading,column_reading]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
