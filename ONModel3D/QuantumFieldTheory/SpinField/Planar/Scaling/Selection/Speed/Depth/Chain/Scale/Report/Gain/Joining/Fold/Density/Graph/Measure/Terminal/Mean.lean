module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Bundle.Recovery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep one bounded exterior observation through a simultaneous change of the interior forecasts. The exterior is charged only once, regardless of the number of old letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open Real (exp)
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype E] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {J : ι → Type} [∀ i, Fintype (J i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {V : ∀ i, Kernel (↥S → A) (J i)}
    {u : ∀ i, J i → Direction} {v : ∀ i, I i → Direction}
    {P : Kernel (↥S → A) E} {a : E → Direction}
    {W : Set Site} {Y : (↥S → A) → Direction}

theorem mean (h : Q.Faithful (P.join (Kernel.independent T)) k r δ τ)
    (hB : 0 ≤ B) (ha : ∀ e, testNorm k r (a e) ≤ B)
    (f g : ∀ i, I i → Direction) (hM : 1 ≤ M) (hd : 0 ≤ δ)
    (hf : ∀ i y, testNorm k r (f i y) ≤ M) (hg : ∀ i y, testNorm k r (g i y) ≤ M)
    (hc : ∀ i, Q.fare (T i) k r (f i-g i) ≤ η) :
    testNorm k r (Q.law (report P a * ∏ i, report (T i) (f i)) -
      Q.law (report P a * ∏ i, report (T i) (g i))) ≤
      B * (((1+δ) * (Fintype.card ι * η) + 2*τ)*M^(Fintype.card ι)) := by
  let F := fun y : ∀ i, I i => ∏ i, f i (y i)
  let G := fun y : ∀ i, I i => ∏ i, g i (y i)
  let R := Kernel.independent T
  have hm := zero_le_one.trans hM
  rw [report_independent,report_independent,report_mul,report_mul]
  have he : (fun y : E × (∀ i, I i) => a y.1 * F y.2) -
      (fun y : E × (∀ i, I i) => a y.1 * G y.2) =
      fun y => a y.1 * ((F-G) y.2) := by
    funext y
    rw [Pi.sub_apply,Pi.sub_apply,mul_sub]
  have ht := h.change (fun y => a y.1 * F y.2) (fun y => a y.1 * G y.2)
    (K := B*(M^(Fintype.card ι)+M^(Fintype.card ι))) (by positivity) (fun y => by
      rw [← mul_sub]
      exact (map_mul_le_mul ..).trans (mul_le_mul (ha _) ((map_sub_le_add ..).trans
        (add_le_add (product_bound hm hf y.2) (product_bound hm hg y.2))) (apply_nonneg ..) hB))
  rw [he] at ht
  have hh := (joint_fare (Q := Q) P R (F-G) a ha).trans
    (mul_le_mul_of_nonneg_left (changed_fare Q T f g hM hf hg hc) hB)
  exact ht.trans ((add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl).trans_eq
    (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal
end
