module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Conserve
import Mathlib.Tactic.Linarith

/-! A positive insertion and the reflected marks have a uniform
separation on the compact product of the test supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Critical MeasureTheory Filter NonGaussian Metric Set QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Element (boxOf Admissible compact_boxOf)
open Planar.Stress.WardFlux (entry)
open FirstZero.Ball (integrate)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} (X : Column g)
    {n : ℕ} {f : Fin n → RealTest} {w : Point 2}


def row (w : Point 2) (x : Config 2 n) : Config 2 (n+1) := Fin.cons w (reflect x)

theorem continuous_reflect : Continuous (reflect (n := n)) :=
  continuous_pi fun i => Element.continuous_reverseTime.comp (continuous_apply i)

theorem continuous_row (w : Point 2) : Continuous (row (n := n) w) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact (continuous_apply i).comp continuous_reflect

theorem past (hf : Admissible f) {x : Config 2 n} (hx : x ∈ boxOf f) (i : Fin n) :
    reflect x i 0 < 0 := by
  simpa only [reflect,Function.comp_apply,reverseTime,ite_true,neg_lt_zero] using
    (hf.future i _ (hx i (mem_univ _)))

theorem nonzero (hw : 0 < w 0) : w ≠ 0 := fun h => hw.ne' (congrFun h 0)

theorem injective (hf : Admissible f) (hw : 0 < w 0)
    {x : Config 2 n} (hx : x ∈ boxOf f) : Function.Injective (row w x) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,Element.reverse_injective.comp (hf.injective hx)⟩
  rintro ⟨i,hi⟩
  exact ((past hf hx i).trans hw).ne (congrFun hi 0)

theorem gap (hf : Admissible f) (hw : 0 < w 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ boxOf f, ∀ i j, i ≠ j →
      10*(r+r) < dist (row w x i) (row w x j) := by
  have h : ∀ y ∈ row w '' boxOf f, Free₀ 0 y := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨injective hf hw hx,fun k => ?_⟩
    change 10*(0:ℝ) < ‖row w x k‖
    rw [mul_zero,norm_pos_iff]
    cases k using Fin.cases with
    | zero => exact nonzero hw
    | succ i => exact fun he => (past hf hx i).ne (congrFun he 0)
  obtain ⟨r,hr,hgap⟩ := apart_compact ((compact_boxOf hf.compact).image (continuous_row w)) h
  exact ⟨r,hr,fun x hx => (hgap _ (mem_image_of_mem _ hx)).1⟩

theorem test_support (A : Config 2 n → ℝ) :
    Function.support (fun x => A x * ∏ i, f i (x i)) ⊆ boxOf f :=
  fun _ hx i _ => subset_tsupport _
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) i (Finset.mem_univ _))

theorem test_continuous (f : Fin n → RealTest) :
    Continuous fun x : Config 2 n => ∏ i, f i (x i) :=
  continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)

def component (l : Fin n → Fin 2) (w : Point 2) (i j : Fin 3) (x : Config 2 n) :=
  entry (Element.G X) l (reflect x) i j w

theorem integrable_component (hf : Admissible f) (hw : 0 < w 0)
    (l : Fin n → Fin 2) (i j : Fin 3) :
    Integrable (fun x => component X l w i j x * ∏ k, f k (x k)) := by
  refine (integrableOn_iff_integrable_of_support_subset (test_support _)).mp
    ((ContinuousOn.mul ?_ (test_continuous f).continuousOn).integrableOn_compact
      (compact_boxOf hf.compact))
  intro x hx
  have hc := (Jump.fields X).smooth _ (Fin.cons (.inr (Matrix.single i j 1)) (.inl ∘ l))
  exact (hc.continuousOn _ (injective hf hw hx)).comp (continuous_row w).continuousWithinAt
    (fun _ hy => injective hf hw hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
