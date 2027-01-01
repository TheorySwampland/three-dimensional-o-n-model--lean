module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Entries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the normalized local price as an estimate for every
cylinder inside the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Finset Reference
open Meet.Reading (project total)
open Meet.Reading.Orbit renaming weight → stageWeight
open Word.Density (weight_nonneg Estimate)
open Reverse (normAt normAt_nonneg)
open Window (coefficient)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N t b n k : ℕ} {q : Letters A} {S : Finset Site} {f : Reverse.Test A N}
open Meet.Detection (signal)
open Meet.Resolvent (Sequence)
open Meet.Posterior (Base)

variable [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {u : Base ℕ X (Test.Dual A)} {s : ℕ} {i : ℤ} {C : ℝ}
    {W : ℤ → Reference.Expansion ℕ A X}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem expand (h : S ⊆ box N) (g : (↥S → A) → ℝ)
    (v : Fin (k+1) → X) :
    ∑ x, g x * ((Test.tests A).cylinders.words u r i S x s (k+1) v) =
      coefficient ((Test.tests A).cylinders.words u r) k s i N (g ∘ project h) v := by
  let φ := signal u r i s (k+1) v
  change (∑ x, g x * φ ((Test.tests A).word S x)) = _
  have he := congrArg φ (Window.extend h g)
  simp only [Meet.Reading.Tests.expand,map_sum,map_smul,smul_eq_mul] at he
  rw [he]
  simp only [coefficient,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rfl

omit [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] in
theorem test_price (hq : ∀ S x, 0 < entries q S x)
    (hp : ∀ f : Reverse.Test A N, Allowed q t b f → ‖coefficient W k s i N f‖ ≤ C)
    (v : Fin (k+1) → X) (hv : ∀ j, ‖v j‖ ≤ 1)
    (hf : ∀ x, |f x| ≤ 1) (n : ℕ) :
    stageWeight t n * |coefficient W k s i N f v| ≤ C * divisor q t b n f := by
  let a := stageWeight t n / divisor q t b n f
  have hd := zero_lt_one.trans_le (divisor_ge q t b n f)
  have ha : 0 ≤ a := div_nonneg (weight_nonneg ..) hd.le
  have he : coefficient W k s i N (a • f) = a • coefficient W k s i N f := by
    simp only [coefficient,Pi.smul_apply,smul_sum,smul_smul,smul_eq_mul]
  have hb := hp _ (allowed_cut hq hf t b n)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha] at hb
  have hm : |coefficient W k s i N f v| ≤ ‖coefficient W k s i N f‖ :=
    (Real.norm_eq_abs _).symm.trans_le (((coefficient W k s i N f).le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun j _ => hv j))))
  have hu := (mul_le_mul_of_nonneg_left hm ha).trans hb
  unfold a at hu
  rwa [div_mul_eq_mul_div,div_le_iff₀ hd] at hu

theorem estimate (hq : ∀ S x, 0 < entries q S x)
    (hp : ∀ f : Reverse.Test A N, Allowed q t b f →
      ‖coefficient ((Test.tests A).cylinders.words u r) k s i N f‖ ≤ C)
    (h : S ⊆ box N) (v : Fin (k+1) → X) (hv : ∀ j, ‖v j‖ ≤ 1) :
    Estimate (entries q S) (fun x =>
      (Test.tests A).cylinders.words u r i S x s (k+1) v / entries q S x) t b C C := by
  intro n f hf
  have he := test_price hq hp v hv (f := f ∘ project h) (fun _ => hf _) n
  rw [← expand,divisor,restrict_one hq,mul_add,mul_one,add_comm C] at he
  refine le_trans (le_of_eq ?_) he
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rw [mul_div_cancel₀ _ (hq S x).ne',mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
