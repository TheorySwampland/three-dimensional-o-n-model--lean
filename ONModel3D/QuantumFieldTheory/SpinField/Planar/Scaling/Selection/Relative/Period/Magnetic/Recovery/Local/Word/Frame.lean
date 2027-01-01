module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Integral


/-! Strip off the empty head and integrate the insertion over one window with fixed tail. This is the common reading used in contact and distant shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open MeasureTheory Filter
open UniqueCFT.Rigidity.Arc (Jet)
open Magnetic.Insertion (hard halveBy)
open Selection.Return.Local.Response
open Placement (place)
open Critical (Spacing)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}

open Flow.Slot (Mass point)
open Placement (Layout)
open Initial.Place (omitAt)
open Mark.Book (Remote)

variable {η : Wide} {q u : ℝ} {k : ℕ} {D : Data n}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (L : Layout F q u k) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (x : Fin k → Flow.Slot.Local F q) (i : Fin k) {O : Family}
    (ho : Exterior F u O)


variable {S : Set (Point 2)} {a : Spacing} (T : Window F q u k S a)

def output := Placement.stack (fun i => place (T.center i) (T.scale i) (x i).val)

theorem others_front (O : Family) (y : S) :
    Full.others (T.layout y) (withHead x) 0 O = join O (output x T) := by
  unfold Full.others
  refine congrArg (join O) ?_
  change Placement.stack _ = _
  rw [Placement.stack]
  have he : (T.layout y).families (omitAt (withHead x) 0) 0 = Placement.empty := by
    rw [Layout.families,omitAt,Function.update_self]
    exact Total.vacant _ _
  rw [he,Full.empty_join]
  refine congrArg Placement.stack (funext fun j => ?_)
  rw [Layout.families,omitAt,Function.update_of_ne j.succ_ne_zero,T.tail,T.fixed]
  rfl

include ho p p' r

variable {V : Values n (Mass F q)} (hv : Recognizes P₀ D V)
    (hpos : 0 < q) (hp : Plain O) (hx : Simple x) (hc : Seed.Clearance T)

include hv hpos hp hx hc

theorem read_front (y : S) :
    pair (P₁ O) (T.atPoint η hA hq V (fun i => Power.pure 1 (point η (x i))) y) =
      (T.zoom.val*a.val)^3 • D.density (join O (output x T)) (T.zoom.val • y.val) := by
  rw [front_value p p' r hA hq x ho T V hv hpos hp hx hc,others_front]

theorem column (l : Dual ℝ (Jet ℂ n)) :
    let f := fun y : Point 2 =>
      T.zoom.val^3 * l (D.density (join O (output x T)) (T.zoom.val • y))
    IntegrableOn f S ∧
      l (pair (P₁ O) (T.column η hA hq V (fun i => Power.pure 1 (point η (x i))))) =
        ∫ y in S, f y := by
  intro f
  refine Total.window_pair hA hq p' O T V _ l _ (fun y => ?_)
  rw [read_front p p' r hA hq x ho T hv hpos hp hx hc,map_smul,smul_eq_mul,mul_pow,
    ← mul_assoc,mul_left_comm ((a.val^3)⁻¹) (T.zoom.val^3),inv_mul_cancel₀ (pow_ne_zero _ a.property.ne'),mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
