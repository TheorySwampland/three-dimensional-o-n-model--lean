module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Clock

/-! The recentered time curve is exactly a tilt in the disk chart.
The two auxiliary turns commute on the common support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ b : ℝ} {R : Spacing}
open Cayley (transform Far)
open Evolution (Source)
open scoped Classical Matrix

theorem commute_turn (d : Scalar.Law Q c Δ) {a b : ℝ} (ha : f.Good a) (hb : f.Good b)
    (hab : (f.turn d.tilts ha).Good b) (hba : (f.turn d.tilts hb).Good a) :
    (f.turn d.tilts ha).turn d.tilts hab = (f.turn d.tilts hb).turn d.tilts hba := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  change f.f (tiltMatrix (-a) *ᵥ (tiltMatrix (-b) *ᵥ x)) =
    f.f (tiltMatrix (-b) *ᵥ (tiltMatrix (-a) *ᵥ x))
  rw [tiltMatrix_tilt,tiltMatrix_tilt,add_comm (-a)]

theorem arc (d : Scalar.Law Q c Δ) (hR : 1 ≤ R.val) (f : Source Q c) :
    Evolution.Arc d hR (path d R f) := by
  unfold Evolution.Arc
  rw [path_zero]
  filter_upwards [clock_far d R f,(transform d (initial d R f.val)).good,
    (Evolution.turn d hR f).good] with t ht hg hv
  refine ⟨hv,?_⟩
  have he : transform d (initial d R (path d R f t).val) =
      (transform d (initial d R f.val)).turn d.tilts hg := by
    rw [path,dite_eq_left ht]
    let a := transform d ((transform d (initial d R f.val)).turn d.tilts hg)
    change transform d ((clock d R f.val t).resize d.scales (one_div_pos.mpr R.property)) = _
    rw [clock,dite_eq_left hg]
    have hr : (⟨1/R.val,one_div_pos.mpr R.property⟩ : Spacing) =
        ⟨R.val⁻¹,inv_pos.mpr R.property⟩ := Subtype.ext (one_div _)
    have hx := congrArg (fun l : Spacing => (a.resize d.scales R.property).resize d.scales
      l.property) hr
    exact (congrArg (transform d) (hx.trans (resize_back d R.property a))).trans
      (Cayley.involution d _)
  let g := transform d (initial d R f.val)
  have h₀ : g.Good (-(π/2)) :=
    Cayley.turnable (Cayley.low d (Evolution.shrink d (Evolution.ratio R hR) f).property)
  have h₁ : (transform d (initial d R (path d R f t).val)).Good (-(π/2)) :=
    Cayley.turnable (Cayley.low d
      (Evolution.shrink d (Evolution.ratio R hR) (path d R f t)).property)
  rw [he] at h₁
  refine Eq.trans ?_ (commute_turn d hg h₀ h₁ hv)
  exact Test.ext (SchwartzMap.ext fun x =>
    congrArg (fun q : Test Q c => q.f (tiltMatrix (- -(π/2)) *ᵥ x)) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
