module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Similarity
import StressTensor.Primary.Cocycle.Rotation

/-! Translated inversion of one charge ratio. The measured ratio
has weight zero, so all geometric factors cancel. The small set of
poles is avoided by a common translation of the entire word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter QFTInfra.Foundation
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open StressTensor.Primary.Cocycle (chart chart_injective chart_ne shift_position)
open UniqueCFT (sqLength sqLength_pos)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (inversionMatrix)
open StressTensor.TwoPoint (reflection_orthogonal)
open Reheat.Reconstruction (inverted)

variable {S : LatticeFamily} {P : FieldLaw 2} {m : ℕ}
    {X : Config 2 (m+m)} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : IsRawField S) (hP : P ∈ family S)

include hS hP

theorem rigid (hi : Function.Injective X) (hQ : Q.transpose * Q = 1) (b : Point 2) :
    ratio P (fun i => Q.mulVec (X i) + b) = ratio P X := by
  obtain ⟨_,_,hr,hk,_⟩ := Sparse.reconstructs hS hP
  have he (x y : Point 2) (hxy : x ≠ y) :
      pair P (Q.mulVec x + b) (Q.mulVec y + b) = pair P x y := by
    have hj : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
    have ht := Equator.Projection.rigid hr hk ![0,0] hj hQ b
    have hv : (fun i => Q.mulVec ((![x,y] : Config 2 2) i) + b) =
        (![Q.mulVec x + b,Q.mulVec y + b] : Config 2 2) := by funext i; fin_cases i <;> rfl
    erw [hv] at ht
    exact congrArg ((2:ℝ) * ·) ht
  unfold ratio Reconstruction.value product
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun l _ => ?_)
    (Finset.prod_congr rfl fun i _ => he _ _ (different hi i))
  exact congrArg (_ * ·) (Equator.Projection.rigid hr hk l hi hQ b)

theorem translate (hi : Function.Injective X) (b : Point 2) :
    ratio P (fun i => X i + b) = ratio P X := by
  simpa only [Matrix.one_mulVec] using rigid hS hP hi (Q := 1) (by simp) b

variable (h : Inverts P m)

include h

private theorem step {b : Point 2} (hb : b ≠ 0) (hi : Function.Injective X)
    (hx : Away X) (he : ∀ i, X i ≠ b) : ratio P (chart b ∘ X) = ratio P X := by
  let Y := fun i => X i - b
  have hy : Function.Injective Y := fun _ _ e => hi (sub_left_inj.mp e)
  have hy' : Away Y := fun i => sub_ne_zero.mpr (he i)
  have hc : Away (chart b ∘ X) := fun i => chart_ne hb (he i)
  have hp : positions (chart b ∘ X) =
      fun i => positions Y i + UniqueCFT.Kelvin.inv b :=
    funext fun i => sub_eq_iff_eq_add.mp (shift_position hb (hx i) (he i))
  rw [← h _ ((chart_injective hb).comp hi) hc,hp,translate hS hP (inverted hy),h _ hy hy']
  simpa only [Y,sub_eq_add_neg] using translate hS hP hi (-b)

private theorem clear {b : Point 2} (hb : b ≠ 0) (hi : Function.Injective X)
    (hx : Away X) (he : ∀ i, X i ≠ UniqueCFT.Kelvin.inv b) :
    ratio P (sqLength b • X) = ratio P X := by
  have hz : Away (positions X) := Equator.Rigid.Reflect.away hx
  have he' (i) : positions X i ≠ b := fun e => he i (by
    rw [← e]; exact (UniqueCFT.Kelvin.inv_inv _).symm)
  have hv : chart b ∘ positions X = fun i => (inversionMatrix b).mulVec
      ((sqLength b • X) i) + b := by
    funext i
    simp only [Function.comp_apply,chart,StressTensor.Primary.move,positions,
      UniqueCFT.Kelvin.inv_inv,Pi.smul_apply,Matrix.mulVec_smul]
  have hj : Function.Injective (sqLength b • X) :=
    fun _ _ e => hi (smul_right_injective _ (sqLength_pos hb).ne' e)
  have hh := step hS hP h hb (inverted hi) hz he'
  rw [hv,rigid hS hP hj (reflection_orthogonal hb),h X hi hx] at hh
  exact hh

theorem Inverts.dilate {b : Point 2} (hb : b ≠ 0) (hi : Function.Injective X) :
    ratio P (sqLength b • X) = ratio P X := by
  obtain ⟨t,ht⟩ := ((Set.finite_range fun i => -X i).union
    (Set.finite_range fun i => UniqueCFT.Kelvin.inv b - X i)).exists_notMem
  let Y := fun i => X i + t
  have hy : Function.Injective Y := fun _ _ e => hi (add_right_cancel e)
  have hy₀ : Away Y := fun i e => ht (.inl ⟨i,(eq_neg_of_add_eq_zero_right e).symm⟩)
  have hy₁ (i) : Y i ≠ UniqueCFT.Kelvin.inv b := by
    intro e
    apply ht
    refine Or.inr ⟨i,?_⟩
    change UniqueCFT.Kelvin.inv b - X i = t
    rw [← e,show Y i = X i + t from rfl,add_sub_cancel_left]
  have hj : Function.Injective (sqLength b • X) :=
    fun _ _ e => hi (smul_right_injective _ (sqLength_pos hb).ne' e)
  have hv : sqLength b • Y = fun i => (sqLength b • X) i + sqLength b • t := by
    funext i
    simp only [Y,Pi.smul_apply,smul_add]
  have hh := clear hS hP h hb hy hy₀ hy₁
  rw [hv,translate hS hP hj,show ratio P Y = ratio P X from translate hS hP hi t] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
