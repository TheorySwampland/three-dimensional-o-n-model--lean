module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Track the moment of the whole jet. Multiplication by a centered input only needs the preceding order of its partner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ} {A B : ℝ} {f g : Ω → Direction}

def BoundedJet (p : Law Ω) (k r : ℕ) (A : ℝ) (f : Ω → Direction) : Prop :=
  Moment p r A (fun x => testNorm k 1 (f x))

theorem shift_norm (k : ℕ) (v : Direction) :
    testNorm (k+1) 1 (PowerSeries.X * v) = testNorm k 1 v := by
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  rw [sum_range_succ']
  simp only [coeff_succ_X_mul,coeff_zero_X_mul,abs_zero,add_zero]

theorem drop_order (k : ℕ) {w : Direction} (hw : constantCoeff w = 0) (v : Direction) :
    testNorm (k+1) 1 (w * v) ≤ testNorm (k+1) 1 w * testNorm k 1 v := by
  obtain ⟨a,rfl⟩ := PowerSeries.X_dvd_iff.mpr hw
  rw [mul_assoc,shift_norm,shift_norm]
  exact map_mul_le_mul _ _ _

namespace BoundedJet

theorem mono (h : BoundedJet p k r A f) (ha : A ≤ B) :
    BoundedJet p k r B f := Moment.mono h ha

theorem project_bound (h : BoundedJet p k r A f) (b : Ω → Y) :
    BoundedJet p k r A (project univ p.mass b f) := by
  unfold BoundedJet at *
  refine ⟨h.nonneg,?_⟩
  have he := h.bound
  simp only [Law.mean,abs_of_nonneg (apply_nonneg ..)] at he ⊢
  exact (project_power p.positive b k r f).trans he

theorem plus (h : BoundedJet p k r A f) (h' : BoundedJet p k r B g) (hr : 0 < r) :
    BoundedJet p k r (A+B) (fun x => f x + g x) := by
  refine (sharp_add hr h h').dom ?_
  intro x
  rw [abs_of_nonneg (apply_nonneg ..),abs_of_nonneg (add_nonneg (apply_nonneg ..) (apply_nonneg ..))]
  exact map_add_le_add _ _ _

theorem minus (h : BoundedJet p k r A f) (h' : BoundedJet p k r B g) (hr : 0 < r) :
    BoundedJet p k r (A+B) (fun x => f x - g x) := by
  have hg : BoundedJet p k r B (fun x => -g x) := by
    simpa only [BoundedJet,map_neg_eq_map] using h'
  simpa only [sub_eq_add_neg] using h.plus hg hr

theorem product (h : BoundedJet p k (2*r) A f) (h' : BoundedJet p k (2*r) B g) :
    BoundedJet p k r (A*B) (fun x => f x * g x) := by
  refine (Update.Fibre.product h h').dom ?_
  intro x
  rw [abs_of_nonneg (apply_nonneg ..),abs_of_nonneg (mul_nonneg (apply_nonneg ..) (apply_nonneg ..))]
  exact map_mul_le_mul _ _ _

theorem positive_product (h : BoundedJet p (k+1) (2*r) A f)
    (h' : BoundedJet p k (2*r) B g) (h₀ : ∀ x, constantCoeff (f x) = 0) :
    BoundedJet p (k+1) r (A*B) (fun x => f x * g x) := by
  refine (Update.Fibre.product h h').dom ?_
  intro x
  rw [abs_of_nonneg (apply_nonneg ..),abs_of_nonneg (mul_nonneg (apply_nonneg ..) (apply_nonneg ..))]
  exact drop_order _ (h₀ x) _

end BoundedJet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
