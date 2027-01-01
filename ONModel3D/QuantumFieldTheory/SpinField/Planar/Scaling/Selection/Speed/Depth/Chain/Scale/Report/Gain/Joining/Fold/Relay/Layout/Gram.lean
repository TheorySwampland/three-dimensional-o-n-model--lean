module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Product
import Mathlib.Tactic.Ring

/-! The measured matrix uses the same finite law in every row. A
uniform real error for the scalar replacements controls its true
formal inverse, with no identity imposed on the empirical mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical TreeJet MeasureTheory WordJet PowerSeries
open Network.Flow.Mark (Book)
open Meet.Graph (Entries)
open scoped Matrix

variable {A κ : Type} [Fintype A] [Fintype κ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {b : Book κ} {D A₀ C₀ q : ℝ} {a : Arm.Rate} (u : Setting ν b D A₀ C₀ q a)
    {S : Finset Site} {Q : Model (↥S → A)} {k : ℕ} {r η : ℝ}
    {L R : κ → Menu (↥S → A)} {M G : Matrix κ κ ℝ}

def gram (Q : Model (↥S → A)) (L R : κ → Menu (↥S → A)) :=
  Matrix.of fun i j => Q.law ((R i).value * (L j).value)

local notation "χ" => precision u
local notation "ε" => χ*(8*D+1)*u.cap

set_option maxHeartbeats 800000 in
theorem gram_bound
    (hL : ∀ z, (L z).Bound k r ε u.cap u.H)
    (hR : ∀ z, (R z).Bound k r ε u.cap u.H)
    (hf : ∀ i j, ∀ x y, Q.Faithful (((R i).p x).join ((L j).p y)) k r χ η)
    (hη : η ≤ χ)
    (hm : ∀ i j, |M i j - Q.mass ((R i).observed * (L j).observed)| ≤ χ) :
    Entries (testNorm k r) (M.map (C : ℝ →+* Direction) - gram Q L R) (χ*loss D u.cap u.H) := by
  intro i j
  let w := Q.mass ((R i).observed * (L j).observed)
  have h₀ : testNorm k r (C (M i j)-C w) ≤ χ := by
    rw [← map_sub,testNorm,radius_C,realNorm_eq]
    exact hm i j
  have h₁ := zero_le_one.trans u.tuning.weight
  have h₂ := (precision_pos u).le
  have he : 0 ≤ ε := (mul_nonneg (mul_nonneg h₂ (add_nonneg
    (mul_nonneg (by norm_num) (zero_le_one.trans u.height)) zero_le_one))
    (zero_le_one.trans u.tuning.cap))
  have ht := (hR i).product (hL j) (hf i j) h₂ hη he h₁
  rw [Matrix.sub_apply,Matrix.map_apply,gram,Matrix.of_apply,← sub_add_sub_cancel _ (C w)]
  rw [← neg_sub,map_neg_eq_map] at ht
  refine (map_add_le_add _ _ _).trans ((add_le_add h₀ ht).trans_eq ?_)
  unfold loss
  ring

theorem invert [DecidableEq κ]
    (hL : ∀ z, (L z).Bound k r ε u.cap u.H)
    (hR : ∀ z, (R z).Bound k r ε u.cap u.H)
    (hf : ∀ i j, ∀ x y, Q.Faithful (((R i).p x).join ((L j).p y)) k r χ η)
    (hη : η ≤ χ)
    (hm : ∀ i j, |M i j - Q.mass ((R i).observed * (L j).observed)| ≤ χ)
    (hg : M * G = 1) (hu : Entries realNorm G 2) :
    gram Q L R * Arm.inverse (gram Q L R) = 1 ∧
      ∀ i j, testNorm k r (Arm.inverse (gram Q L R) i j) ≤ 5 ∧
        testNorm k r (Arm.inverse (gram Q L R) i j - C (G i j)) ≤ u.δ :=
  gram_inverse hg hu (gram_bound u hL hR hf hη hm) (precision_small u).1 (precision_small u).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
