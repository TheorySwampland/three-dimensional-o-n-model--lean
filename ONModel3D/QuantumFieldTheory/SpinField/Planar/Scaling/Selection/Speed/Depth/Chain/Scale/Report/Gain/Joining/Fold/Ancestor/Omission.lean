module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Conditional

/-! Forgetting the coarse box commutes with first resampling the fine box. Only the coarse letters outside it must ignore the deleted inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

variable {Ω Y Z : Type} [Fintype Ω] {q : Ω → ℝ} {b : Ω → Y} {c : Ω → Z}
    {W V f g : Ω → Direction}

variable {A B : Type} {a : Ω → A} {e : Ω → B}

def cylinder (c : Ω → Z) (x y : Ω) : Direction :=
  if c y = c x then 1 else 0

def Avoids (q : Ω → ℝ) (a : Ω → A) (b : Ω → Y) (c : Ω → Z) :=
  ∀ x y z, b y = b z →
    project univ q a (cylinder c x) y = project univ q a (cylinder c x) z

theorem against (hq : ∀ x, 0 < q x) (a : Ω → A) (f g : Ω → Direction)
    (hf : ∀ x y, a x = a y → f x = f y) :
    average univ q (fun x => g x * f x) =
      average univ q (fun x => project univ q a g x * f x) := by
  calc
    _ = average univ q (fun x => f x * g x) :=
      congrArg (average univ q) (funext fun _ => mul_comm _ _)
    _ = average univ q (fun x => f x * project univ q a g x) :=
      average_project (fun x _ => (hq x).le) g f hf
    _ = _ := congrArg (average univ q) (funext fun _ => mul_comm _ _)

theorem cross_project (hq : ∀ x, 0 < q x) (hb : ∀ x y, a x = a y → b x = b y)
    (h : Avoids q a b c) (hf : ∀ x y, a x = a y → f x = f y) :
    project univ q c f = project univ q c (project univ q b f) := by
  funext x
  rw [project_average,project_average q c (project univ q b f)]
  refine congrArg (C (mass univ q c x)⁻¹ * ·) ?_
  exact (against hq a f (cylinder c x) hf).trans
    ((average_project (fun z _ => (hq z).le) f _ (h x)).trans
      (against hq a (project univ q b f) (cylinder c x)
        (fun u v hu => project_const (hb u v hu) _ _ _)).symm)

theorem omission (hq : ∀ x, 0 < q x) (hb : ∀ x y, a x = a y → b x = b y)
    (h : Avoids q a b c) (hw : ∀ x y, a x = a y → W x = W y)
    (hW : ∀ x, constantCoeff (W x) = 1) (hf : ∀ x y, a x = a y → f x = f y) :
    conditional q c W f = conditional q c W (conditional q b W f) := by
  have he := cross_project (f := fun u => W u * f u) hq hb h
    (fun x y e => by rw [hw x y e,hf x y e])
  have he' := cross_project (f := fun u => W u * conditional q b W f u) hq hb h
    (fun x y e => by rw [hw x y e,conditional_same q W f (hb x y e)])
  have hh := funext (weighted hq hW b f)
  rw [hh] at he'
  funext x
  exact congrArg (· * (project univ q c W x)⁻¹) (congrFun (he.trans he'.symm) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
