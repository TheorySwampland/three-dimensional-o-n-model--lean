module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Even
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Fibre
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Regroup

/-! Each disclosed list carries one distribution of the residual radii
and one set of charge shifts, independent of the two remaining sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

open MeasureTheory StatisticalMechanics.PhaseDiagram XY Bridge.Orientation
open Switch (Mass layer scaled)

variable {I E : Type} [Fintype I]
local notation "B" => List (I × I)

omit [Fintype I] in
private theorem split_perm (l : B) {f g : B → B → ℝ}
    (h : ∀ d r, List.Perm l (d ++ r) → f d r = g d r) : Loop.split l f = Loop.split l g := by
  induction l generalizing f g with
  | nil => exact h [] [] .nil
  | cons e l ih =>
    rw [Loop.split_cons,Loop.split_cons]
    exact congrArg₂ (· + ·) (ih fun d r hd => h _ _ (hd.cons e))
      (ih fun d r hd => h _ _ ((hd.cons e).trans List.perm_middle.symm))

theorem split_orient (l : B) (p : Charge I) (f : B → B → ℝ) :
    Loop.split l f * orient l p =
      Loop.split l (fun d r => f d r * orient (d ++ r) p) := by
  rw [mul_comm,← Loop.split_mul]
  apply split_perm
  intro d r hd
  have he : orient l p = orient (d ++ r) p := by
    unfold orient
    apply integral_congr_ae
    filter_upwards with z
    rw [(hd.map (fun e => XY.re (z e.1 / z e.2))).prod_eq]
  rw [he,mul_comm]

def shift (d : B) (t : Fin d.length → Bool) : Charge I :=
  if hd : orient d 1 ≠ 0 then (even_shift d hd).choose t else 1

theorem shift_eq (d r : B) (hd : orient d 1 ≠ 0) (p : Charge I) :
    orient (d ++ r) p = (2 ^ d.length : ℝ)⁻¹ *
      ∑ t, orient r (p * shift d t ^ 2) := by
  simpa only [shift,dite_eq_left hd] using (even_shift d hd).choose_spec r p

variable [DecidableEq I] [Fintype E] (g : Graph I E) (J : E → ℝ)

/-- Reading of the two Fourier coefficients after a fixed disclosure.
The exposed site y has radius zero in the residual graph. -/
def piece (y : I) (A D : Charge I) (ends : List I) (d : B) : ℝ :=
  Loop.disc y d * (2 ^ d.length : ℝ)⁻¹ *
    ∑ t : Fin d.length → Bool, ∫ p, (ends.map p).prod *
      (coefficient g.charge (scaled g J p) (A * shift d t) *
       coefficient g.charge (scaled g J p) (D * shift d t)) ∂Radius.law y d

private theorem series (hJ : ∀ e, 0 ≤ J e) (y : I) (A D : Charge I) (ends : List I)
    (d : B) (t : Fin d.length → Bool) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * layer g J (fun r =>
      Loop.factor y d r ends * (orient r (A / D) * orient r (A * D * shift d t ^ 2))) n [])
      (∫ p, (ends.map p).prod *
        (coefficient g.charge (scaled g J p) (A * shift d t) *
          coefficient g.charge (scaled g J p) (D * shift d t)) ∂Radius.law y d) := by
  have h := Switch.integral_product_series g J y d hJ (A * shift d t) (D * shift d t) ends
  have he : A * shift d t * (D * shift d t) = A * D * shift d t ^ 2 := by
    rw [sq,mul_mul_mul_comm]
  have hf (r : B) : orient r (D/A) = orient r (A/D) := by rw [← orient_inv,inv_div]
  simpa only [he, mul_div_mul_right_eq_div,hf,mul_comm (orient _ (A/D))] using h

theorem piece_series (hJ : ∀ e, 0 ≤ J e) (y : I) (A D : Charge I) (ends : List I)
    (d : B) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * layer g J (fun r =>
      Loop.disc y d * Loop.factor y d r ends * orient r (A / D) *
        orient (d ++ r) (A * D)) n []) (piece g J y A D ends d) := by
  let X := fun t (r : B) =>
    Loop.factor y d r ends * (orient r (A / D) * orient r (A * D * shift d t ^ 2))
  have he (r : B) : Loop.disc y d * Loop.factor y d r ends * orient r (A/D) *
      orient (d ++ r) (A*D) =
      (Loop.disc y d * (2 ^ d.length : ℝ)⁻¹) * ∑ t, X t r := by
    by_cases h : Loop.disc y d = 0
    · simp [h]
    rw [shift_eq _ _ (Loop.disc_support y d h)]
    simp only [X,← Finset.mul_sum]
    ring
  have hsum := (hasSum_sum (s := Finset.univ)
    (fun t _ => series g J hJ y A D ends d t)).mul_left
      (Loop.disc y d * (2 ^ d.length : ℝ)⁻¹)
  simp only [he,Switch.layer_const_mul,Switch.layer_sum]
  simpa only [piece, X, ← Finset.mul_sum,mul_left_comm (Loop.disc y d * _)] using hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
