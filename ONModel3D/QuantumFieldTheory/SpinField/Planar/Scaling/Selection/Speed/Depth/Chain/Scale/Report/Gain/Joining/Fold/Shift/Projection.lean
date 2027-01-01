module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Decomposition

/-! Bound the weighted projection on the large exterior and then restore its contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω I J Z : Type} [Fintype Ω] {p : Law Ω}
    {a : Ω → I} {b : Ω → J} {c : Ω → Z}
    {V W K F T : Ω → Direction} {k r : ℕ} {A B D H R S E L : ℝ}

def error (R A E D B : ℝ) := (R*(1+A) + (E+E*A)*D)*B

theorem projected (ha : ∀ x y, c x = c y → a x = a y)
    (hb : ∀ x y, c x = c y → b x = b y)
    (hk : ∀ x, constantCoeff (K x) = 1) (hv : ∀ x y, c x = c y → V x = V y)
    (hT : BoundedJet p k 8 (1+A) (centeredTest p a K F))
    (hA : BoundedJet p k 16 A (conditional p.mass a K F))
    (hR : BoundedJet p k 8 R (fun x => W x-K x*V x))
    (hD : BoundedJet p k 8 D V)
    (h₁ : BoundedJet p k 8 E (gap p a c (fun y => K y*F y)))
    (h₂ : BoundedJet p k 16 E (gap p a c K))
    (hB : BoundedJet p k 4 B (fun x => (project univ p.mass b W x)⁻¹)) :
    BoundedJet p k 2 (error R A E D B) (conditional p.mass b W (centeredTest p a K F)) := by
  let G := centeredTest p a K F
  have he := ((hR.product (r := 4) hT).project_bound c).plus
    ((h₁.minus (h₂.product (r := 8) hA) (by decide)).product (r := 4) hD) (by decide)
  have hf : BoundedJet p k 4 (R*(1+A) + (E+E*A)*D)
      (project univ p.mass c (fun x => W x * G x)) := by
    rw [show project univ p.mass c (fun x => W x * G x) = _ from funext (split ha hk hv p F W)]
    exact he
  have hz := hf.project_bound b
  rw [show project univ p.mass b (project univ p.mass c (fun x => W x * G x)) = _ from
    funext (project_project p.positive hb _)] at hz
  exact hz.product (r := 2) hB

theorem uncenter (b : Ω → J) (W F : Ω → Direction)
    (hU : BoundedJet p k 2 L T)
    (hc : |coeff k (reading p T (centeredTest p b W F))| ≤ A)
    (he : BoundedJet p k 2 E (conditional p.mass b W F)) :
    |coeff k (reading p T F)| ≤ A + L*E := by
  unfold centeredTest at hc
  rw [reading_sub,map_sub] at hc
  exact (show ∀ x y : ℝ, |x| ≤ |x-y|+|y| from fun x y =>
    (show |x| = |x-y+y| by rw [sub_add_cancel]).trans_le (abs_add_le ..)) _ _ |>.trans
      (add_le_add hc ((hU.product (r := 1) he).read le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
