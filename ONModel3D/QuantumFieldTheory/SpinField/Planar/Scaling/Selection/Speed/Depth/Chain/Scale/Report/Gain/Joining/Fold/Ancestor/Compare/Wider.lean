module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the same larger window for both translated densities and the induction hypothesis at every lower order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open Reference Meet Filter Real
open StatisticalMechanics (move)
open Word.Survey (Sheet innerSheet)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {a : ℕ → ℝ} {T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {B M k : ℕ} {D H : ℝ}

variable [MeasurableSingletonClass A]

theorem shifted_square (ha : PositiveScale l a)
    (hq : ∀ s i S y, 0 < entries (q s i) S y)
    (hh : ∀ s i, Homogeneous (q s i))
    (h : WholeAt l a T q U (B+1) k D) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s →
    (i+1).natAbs ≤ T s → ∀ x : X, ‖x‖ ≤ 1 →
    let N := ⌈exp (B*window a s)⌉₊
    ∀ j < k, ∀ v : Site, ‖v‖ ≤ 1 →
      (table (q s i) (hq s i) (box (4*N))).mean
        (fun y => |coeff j (translated (q s i) (U i) s x v (box (4*N)) y)|^2)
        ≤ exp (D*window a s) := by
  unfold WholeAt at h
  filter_upwards [ha.large,extend_window ha B,h] with s hs hw h i hi h₁ h₂ x hx
  intro N j hj v hv
  refine (translated_moment (U i) s x (hq s i) (hh s i) v (box (4*N)) j 2).trans_le ?_
  exact h i (wider_offset hs hi) h₁ h₂ (1+4*N) hw _ (translated_box hv N)
    x hx j hj.le

omit [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem previous_orders (ha : PositiveScale l a)
    (h : ∀ j < k, Lattice.Close l a T U j) (B M : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s →
    (i+1).natAbs ≤ T s → ∀ x : X, ‖x‖ ≤ 1 →
    let N := ⌈exp (B*window a s)⌉₊
    ∀ j < k, ∀ g : Sheet N A → ℝ, (∀ y, |g y| ≤ 1) →
      ∀ v : Site, ‖v‖ ≤ 1 → |Lattice.w (U i) s j x v g| ≤ a s^M := by
  have hl := (eventually_all_finset (range k)).mpr fun j hj =>
    h j (mem_range.mp hj) (B+1) M (by omega)
  filter_upwards [ha.large,extend_window ha B,hl] with s hs hw h i hi h₁ h₂ x hx
  intro N j hj g hg v hv
  exact h j (mem_range.mpr hj) i (wider_offset hs hi) h₁ h₂ x hx (4*N)
    (test_sheet hw).1 g hg v (hv.trans (test_sheet hw).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
