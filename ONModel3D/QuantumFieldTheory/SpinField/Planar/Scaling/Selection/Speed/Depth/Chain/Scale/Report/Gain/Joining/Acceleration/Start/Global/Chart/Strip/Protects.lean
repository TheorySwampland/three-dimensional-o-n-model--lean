module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip.Guarded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Retained

/-! Restrict price and support tests to the diagrams that can occur with the fixed auxiliary cloud. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip

open Network Network.Flow
open Network.Flow.Mark (Book)
open Critical (Spacing)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ}
    {B : Spacing} {a b c d : ℕ} {t : Item} {D : ℝ}

set_option maxHeartbeats 700000

open Spherical.Projection.Registration (Model)
open Seed.Cap.Occupied.History (Cloud)
variable {M : Model F} {u v g : Graph} {p : Cloud}
open Shield.Frontier.Letter.Activation.Record.Arc
open Letter.Period.Magnetic (N)
open Spherical.Atlas (Cell)
variable {n : ℕ}
local notation "V" => Surface.Chart M n
local notation "step" => 1/(n:ℝ)

def Protects (p : Cloud) (R : Rows M n) : Prop :=
  ∀ i j (w : V), Guarded M p w.val → ∀ f : Table.Map V,
    (∀ v, Guarded M p v.val → f v = 0) → N.eval _ (R i j w) f = 0

def Allowance (p : Cloud) (θ : Wide) (R : Rows M n) (η : Wide) (B : ℝ) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → ∀ hh : a.val ≤ θ.val, ∀ i (g : V), Guarded M p g.val →
    ‖adjust p.point p.height p.pos hh (∑ z, R z i g)‖ ≤
      Background.price M p.point p.height (step) a g.val *
        (((retainedCount p.point p.height n : ℕ) : ℝ) +
          Background.extent p.point p.height (step) g.val F) * B^(i+1)

theorem Protects.add {R S : Rows M n} (hR : Protects p R) (hS : Protects p S) :
    Protects p (R + S) := by
  intro i j w hw f hf
  simp only [Pi.add_apply,map_add,_root_.add_apply,hR i j w hw f hf,hS i j w hw f hf,add_zero]

theorem protected_test (p : Cloud) (R : Rows M n)
    (hR : Protects p R) (g : V) (hg : Guarded M p g.val) (z : Cell n) (j : ℕ)
    {f u : Table.Map V} (hu : ∀ v, Guarded M p v.val → f v = u v) :
    N.eval _ (R z j g) f = N.eval _ (R z j g) u := by
  rw [← sub_eq_zero,← map_sub]
  exact hR z j g hg _ (fun v hv => by change f v - u v = 0; rw [hu v hv,sub_self])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip
end
