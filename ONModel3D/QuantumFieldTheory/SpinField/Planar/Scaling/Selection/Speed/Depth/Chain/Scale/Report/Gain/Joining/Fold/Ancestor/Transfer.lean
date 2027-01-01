module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Omission
import Mathlib.Tactic.Ring

/-! Exact one-step error after a change of coarse potential. Any exterior renormalization cancels before coefficient estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

variable {Ω Y Z : Type} [Fintype Ω] {q : Ω → ℝ} {b : Ω → Y} {c : Ω → Z}
    {W V f g : Ω → Direction}

variable {A B : Type} {a : Ω → A} {e : Ω → B}

variable {L : Ω → Direction}

theorem projected_product (hq : ∀ x, 0 < q x) (hc : ∀ x y, e x = e y → c x = c y)
    (hg : ∀ x y, e x = e y → g x = g y) (W : Ω → Direction) :
    project univ q c (fun y => project univ q e W y * g y) =
      project univ q c (fun y => W y * g y) := by
  have he := funext (project_mul q W hg)
  rw [← he]
  exact funext (project_project hq hc _)

theorem innovation (hq : ∀ x, 0 < q x) (hc : ∀ x y, e x = e y → c x = c y)
    (hW : ∀ x, constantCoeff (W x) = 1) (f : Ω → Direction) (x : Ω) :
    project univ q c (fun y => project univ q e W y *
      (conditional q e W f y - conditional q c W f y)) x = 0 := by
  have h₁ (x y) (h : e x = e y) :
      conditional q e W f x = conditional q e W f y := conditional_same q W f h
  have h₂ (x y) (h : e x = e y) :
      conditional q c W f x = conditional q c W f y := conditional_same q W f (hc x y h)
  simp only [mul_sub,project_sub,projected_product hq hc h₁ W,projected_product hq hc h₂ W]
  have hw := funext (weighted hq hW e f)
  rw [weighted hq hW c,← project_project hq hc (fun y => W y * conditional q e W f y),
    hw,project_project hq hc,sub_self]

def error (q : Ω → ℝ) (e : Ω → B) (c : Ω → Z) (W V L f : Ω → Direction) (x : Ω) :=
  project univ q c (fun y => (V y - project univ q e W y * L y) *
    (conditional q e W f y - conditional q c W f y)) x * (project univ q c V x)⁻¹

theorem change_weight (hq : ∀ x, 0 < q x) (hc : ∀ x y, e x = e y → c x = c y)
    (hW : ∀ x, constantCoeff (W x) = 1) (hV : ∀ x, constantCoeff (V x) = 1)
    (hl : ∀ x y, c x = c y → L x = L y) (f : Ω → Direction) (x : Ω) :
    conditional q c V (conditional q e W f) x =
      conditional q c W f x + error q e c W V L f x := by
  let R := conditional q e W f
  let U := conditional q c W f
  have he : project univ q c (fun y => project univ q e W y * L y * (R y - U y)) x = 0 := by
    have hh : (fun y => project univ q e W y * L y * (R y - U y)) =
        fun y => project univ q e W y * (R y - U y) * L y := funext fun _ => mul_right_comm _ _ _
    rw [hh,project_mul q _ hl]
    exact (congrArg (· * L x) (innovation hq hc hW f x)).trans (zero_mul _)
  have hu : project univ q c (fun y => V y * U y) x =
      project univ q c V x * U x :=
    project_mul (b := c) (V := U) q V (fun _ _ h => conditional_same q W f h) x
  have hz : constantCoeff (project univ q c V x) ≠ 0 := by
    rw [project_one hq hV]
    exact one_ne_zero
  change project univ q c (fun y => V y * R y) x * (project univ q c V x)⁻¹ =
    U x + project univ q c (fun y => (V y - project univ q e W y * L y) *
      (R y - U y)) x * (project univ q c V x)⁻¹
  simp only [sub_mul,project_sub,he,sub_zero]
  have h' : project univ q c (fun y => V y * (R y - U y)) x =
      project univ q c (fun y => V y * R y) x - project univ q c V x * U x := by
    simp only [mul_sub,project_sub,hu]
  rw [h',sub_mul,mul_right_comm (project univ q c V x),PowerSeries.mul_inv_cancel _ hz,one_mul]
  ring

theorem retain (hq : ∀ x, 0 < q x) (hb : ∀ x y, a x = a y → b x = b y)
    (hc : ∀ x y, e x = e y → c x = c y) (h : Avoids q a b c)
    (hw : ∀ x y, a x = a y → W x = W y) (hf : ∀ x y, a x = a y → f x = f y)
    (hW : ∀ x, constantCoeff (W x) = 1) (hV : ∀ x, constantCoeff (V x) = 1)
    (hl : ∀ x y, c x = c y → L x = L y) (x : Ω) :
    conditional q c V (conditional q e W f) x =
      conditional q c W (conditional q b W f) x + error q e c W V L f x :=
  (change_weight hq hc hW hV hl f x).trans
    (congrArg (· + error q e c W V L f x) (congrFun (omission hq hb h hw hW hf) x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
