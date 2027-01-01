module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Segment

/-! Differentiate the actual position-resolved contraction first and then iterate through the prescribed levels. The chosen side and mark number do not change the total derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Letter.Period.Magnetic.Insertion.Tree.Route (Words Adjacent Tangent Dual)
open Spherical Spherical.Mixed
open UniqueCFT.Rigidity.Arc (Jet)
open Critical (Spacing)
open scoped Classical

variable {κ ι : Type} {n : ℕ} [Fintype κ] (b : Book κ)
    {W : Letter.Period.Magnetic.Insertion.Tree.Route.Test (n+1)} {V H : Letter.Period.Magnetic.Insertion.Tree.Route.Test n}
    {D' : Module.End (Jet ℂ (n+1)) (κ → Jet ℂ (n+1))}
    {D : Module.End (Jet ℂ n) (κ → Jet ℂ n)} {C : Matrix κ κ (Jet ℂ n)}
    {x : Words (n+1)} {v d : Words n} (z u : Atlas.Space)

theorem derivative_wall (V H : Letter.Period.Magnetic.Insertion.Tree.Route.Test n) (D : Module.End (Jet ℂ n) (κ → Jet ℂ n))
    (C : Matrix κ κ (Jet ℂ n)) (q : Sphere) (v d : Words n) :
    let c := screen b D V H C u z q
    d - (∑ i, (∑ j, correction b z u V H D C q v d i j) • lift _ u z (b.front _ q i)) =
      c.wall.erase d + c.wall.inside v + c.wall.inverse v := by
  change _ = d - (∑ i, (∑ j, Book.entry D i j * V (lift _ u z (b.rear _ q j) * d)) •
    lift _ u z (b.front _ q i)) +
    -(∑ i, (∑ j, Book.entry D i j * H (lift _ u z (b.rear _ q j) * v)) •
      lift _ u z (b.front _ q i)) +
    ∑ i, (∑ j, C i j * V (lift _ u z (b.rear _ q j) * v)) • lift _ u z (b.front _ q i)
  simp only [correction,mul_add,sum_add_distrib,Finset.sum_neg_distrib,neg_smul,add_smul]
  abel

variable (h : Adjacent W V H) (hd : Dual D' D C) {y : Branch (Words n) ι}
include h hd

theorem tangent_screen (hx : Tangent x y.base y.total) (q : Sphere) (k : Bool) (i : ι) :
    let r := (screen b D V H C u z q).wall.pass k i y
    Tangent (project b W D' z u q x) r.base r.total := by
  have ht := hx.sub (tangent_strip b z u h hd hx q)
  rw [derivative_wall] at ht
  exact ht

theorem tangent_segment (hx : Tangent x y.base y.total) (B : Spacing) (q : Sphere)
    (k : ℕ → Bool) (e : ℕ → ι) (m : ℕ) :
    let r := segment b D C V H z u q B k e y m
    Tangent (chain b W D' B z u q x m) r.base r.total := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    exact tangent_screen b z u h hd (y := segment b D C V H z u q B k e y m) ih
      (Book.sphere B q m) (k m) (e m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
