module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Frame


/-! Pass from coordinate integrability to the original finite jet. The same graph then integrates every linear reading of the density. -/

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

theorem integrable_jet {S : Set (Point 2)} {f : Point 2 → Jet ℂ n}
    (h : ∀ l : Dual ℝ (Jet ℂ n), IntegrableOn (fun y => l (f y)) S) :
    IntegrableOn f S := by
  have he : f = (fun y => ∑ i, component i (f y) • basis n i) :=
    funext fun y => (Recovery.assemble (f y)).symm
  rw [he]
  exact integrable_finsetSum _ fun i _ => (h (component i)).smul_const _

theorem jet_integral {S : Set (Point 2)} {f : Point 2 → Jet ℂ n} {b : Jet ℂ n}
    (h : ∀ l : Dual ℝ (Jet ℂ n),
      IntegrableOn (fun y => l (f y)) S ∧ l b = ∫ y in S, l (f y)) :
    IntegrableOn f S ∧ b = ∫ y in S, f y := by
  have hi := integrable_jet (fun l => (h l).1)
  refine ⟨hi,sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun l => ?_)⟩
  rw [map_sub,sub_eq_zero]
  exact (h l).2.trans (l.toContinuousLinearMap.integral_comp_comm hi)

variable {S : Set (Point 2)} {a : Spacing} (T : Window F q u k S a)
    {V : Values n (Mass F q)} (hv : Recognizes P₀ D V)
    (hpos : 0 < q) (hp : Plain O) (hx : Simple x) (hc : Seed.Clearance T)

include ho p p' r hv hpos hp hx hc

theorem integrate (hz : T.zoom.val = 1) :
    let f := D.density (join O (output x T))
    IntegrableOn f S ∧
      pair (P₁ O) (T.column η hA hq V (fun i => Power.pure 1 (point η (x i)))) =
        ∫ y in S, f y := by
  intro f
  refine jet_integral (fun l => ?_)
  have he := column p p' r hA hq x ho T hv hpos hp hx hc l
  simpa only [hz,one_pow,one_mul,one_smul] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
