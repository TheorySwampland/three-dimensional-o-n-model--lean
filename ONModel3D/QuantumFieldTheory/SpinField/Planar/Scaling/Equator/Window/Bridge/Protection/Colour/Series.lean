module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Gate
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Product
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Transfer

/-! A single product series describes both the original expansion
and any fixed FK record. Its absolute majorant is independent of the
spins and of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour

open NonGaussian.Bridge (Graph)
open StatisticalMechanics.PhaseDiagram
open MeasureTheory

abbrev Mask (E : Type) := Fin 2 → E → Option Bool

def blank (E : Type) : Mask E := fun _ _ => none

variable {I E : Type} [Fintype E] (g : Graph I E) (q : I → ℝ) (m : Mask E)

def slice (n : Config E) (η : I → Spin 2) : ℝ :=
  ∏ c, ∏ e, piece (m c e) (argument g q η c e) (n c e)

def result (η : I → Spin 2) : ℝ :=
  ∏ c, ∏ e, value (m c e) (argument g q η c e)

def major (n : Config E) : ℝ :=
  ∏ c, ∏ e, (g.weaken q e)^(n c e) / (Nat.factorial (n c e) : ℝ)

private theorem expansion (x : Fin 2 → E → ℝ) :
    HasSum (fun n : Config E => ∏ c, ∏ e, piece (m c e) (x c e) (n c e))
      (∏ c, ∏ e, value (m c e) (x c e)) := by
  let f (p : Fin 2 × E) := piece (m p.1 p.2) (x p.1 p.2)
  let s (p : Fin 2 × E) := value (m p.1 p.2) (x p.1 p.2)
  have hh (p) : HasSum (f p) (s p) := piece_sum _ _
  have hs := (XY.Current.product_series _ f s hh (fun p => (hh p).summable.norm)).1
  apply (Equiv.curry (Fin 2) E ℕ).hasSum_iff.mp
  simpa only [f,s,Fintype.prod_prod_type] using! hs

theorem slice_sum (η : I → Spin 2) :
    HasSum (fun n => slice g q m n η) (result g q m η) :=
  expansion m (argument g q η)

theorem major_summable : Summable (major g q) := by
  have h := (expansion (blank E) (fun _ => g.weaken q)).summable
  refine h.congr fun n => ?_
  simp only [major,piece,gate,blank,mul_one]

theorem slice_bound (n : Config E) (η : I → Spin 2) :
    |slice g q m n η| ≤ major g q n := by
  have h (c : Fin 2) (e : E) : |argument g q η c e| ≤ g.weaken q e := by
    rw [argument,abs_mul,abs_of_nonneg (g.weaken_nonneg q e),abs_mul]
    exact mul_le_of_le_one_right (g.weaken_nonneg q e)
      ((mul_le_of_le_one_right (abs_nonneg _)
        (Critical.Activation.abs_coord_le (N := 2) c (η (g.right e)))).trans
          (Critical.Activation.abs_coord_le (N := 2) c (η (g.left e))))
  simp only [slice,major,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    fun c _ => Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e _ => piece_bound _ (h c e) _

theorem continuous_slice (n : Config E) : Continuous (slice g q m n) := by
  have h (c : Fin 2) (e : E) : Continuous fun η => argument g q η c e := by
    have hc (i : I) : Continuous (fun η : I → Spin 2 => (η i).val c) :=
      (EuclideanSpace.proj c).continuous.comp
        (show Continuous fun η : I → Spin 2 => (η i).val from
          continuous_subtypeVal.comp (continuous_apply i))
    exact ((hc _).mul (hc _)).const_mul _
  refine continuous_finsetProd _ fun c _ => continuous_finsetProd _ fun e _ => ?_
  exact (((h c e).pow _).div_const _).mul ((continuous_gate _ _).comp (h c e))

variable [Fintype I]

theorem integral_sum :
    HasSum (fun n => ∫ η, slice g q m n η ∂spinProduct 2 I)
      (∫ η, result g q m η ∂spinProduct 2 I) := by
  classical
  refine hasSum_integral_of_dominated_convergence (fun n _ => major g q n)
    (fun n => (continuous_slice g q m n).aestronglyMeasurable)
    (fun n => .of_forall fun η => ?_) (.of_forall fun _ => major_summable g q)
    (integrable_const _) (.of_forall fun η => slice_sum g q m η)
  rw [Real.norm_eq_abs]
  exact slice_bound g q m n η

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour
end
