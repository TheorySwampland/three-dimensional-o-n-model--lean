module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer

/-! The unperturbed row is a bounded reading. Translation moves a
normalized outer reading to the corresponding translated charge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Stress Finset
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (gibbsAverage freeCube prediction Row)
open Dose.Prediction (Clear)
open NonGaussian.Bridge.Arm (readCharge)
open Heat (cosine)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {β C N : ℝ} {ν : Collision.State} {R S : ℕ} {l : Observable → ℝ}

theorem Bounded.mono {M : ℝ} (h : Bounded β l R N) (hNM : N ≤ M) : Bounded β l R M :=
  fun X hX hd => (h X hX hd).trans (mul_le_mul_of_nonneg_right hNM (Detect.prediction_nonneg _ _))

theorem Reader.mono (h : Reader β S l) (hr : R ≤ S) : Reader β R l where
  add := h.add
  smul := h.smul
  update Λ hΛ := h.update Λ (hΛ.trans (Cut.box_subset hr))

theorem expect_reader (hν : Row β ν) (S : ℕ) :
    Reader β S (fun X => ∫ σ, X σ ∂ν.toMeasure) where
  add X Y hX hY := integral_add ((IsBoundedObservable.of_continuous hX).integrable _)
    ((IsBoundedObservable.of_continuous hY).integrable _)
  smul a X _ := integral_const_mul _ _
  update Λ _ X hX := by
    have h := Detect.integral_gibbsAverage_mul (Λ := Λ) hν.gibbs
      (.of_continuous hX) (Y := fun _ => 1) (.of_continuous continuous_const) fun _ _ => rfl
    simpa only [mul_one] using h

theorem expect_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ β ν, Row β ν → ∀ R : ℕ, 0 < R →
    Bounded β (fun X => ∫ σ, X σ ∂ν.toMeasure) R C := by
  obtain ⟨C,hC,_,hc,_⟩ := Insertion.interiors Current.bounded_twist
  refine ⟨C,hC,fun β ν hν R hR X hX hd => ?_⟩
  have hz : Clear (fun _ : Unit => (0:Site)) (fun _ => R) univ :=
    fun i _ => ⟨hR,fun j hij => (hij (Subsingleton.elim i j)).elim⟩
  have h := (hc β ν hν (move 0 (box (4*R)))).bound (F := fun _ : Unit => X) hz
    (fun _ => Finset.Subset.refl _) (fun _ => .of_continuous hX) (fun _ => hd)
  have he (σ : SpinConfiguration 2) : moveSpin 0 σ = σ := by
    funext x
    change σ (0+x) = σ x
    rw [zero_add]
  simpa only [Fintype.prod_unique,he] using h

theorem shift_read (hν : Row β ν) (p : Charge Site) (z : Site) :
    readCharge ν (shifted z p) = readCharge ν p :=
  hν.integral_translate z (cosine p).continuous.measurable

theorem shift_outer (hν : Row β ν) (p : Charge Site) (z : Site)
    {X : Observable} (hX : Continuous X) :
    outer ν (shifted z p) (fun σ => X (moveSpin z σ)) = outer ν p X := by
  have he := hν.integral_translate z (hX.mul (cosine p).continuous).measurable
  rw [outer,outer,shift_read hν,hν.integral_translate z hX.measurable]
  exact congrArg (fun x => x / readCharge ν p - ∫ σ, X σ ∂ν.toMeasure) he

theorem shift_bond (hν : Row β ν) (x y z : Site) (j : Fin 3) :
    outer ν (evaluation x / evaluation y) (bondValue 2 (z,j)) =
      outer ν (evaluation (x-z) / evaluation (y-z)) (bondValue 2 (0,j)) := by
  have he : shifted z (evaluation (x-z) / evaluation (y-z)) = evaluation x / evaluation y := by
    ext w : 1
    change w (z+(x-z)) / w (z+(y-z)) = w x / w y
    rw [show z+(x-z) = x by abel,show z+(y-z) = y by abel]
  have hh : (fun σ => bondValue 2 (0,j) (moveSpin z σ)) = ⇑(bondValue 2 (z,j)) := by
    funext σ
    rw [bondValue_apply,bondValue_apply]
    simp [target,moveSpin]
  rw [← he,← hh]
  exact shift_outer hν _ _ (bondValue 2 (0,j)).continuous

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
