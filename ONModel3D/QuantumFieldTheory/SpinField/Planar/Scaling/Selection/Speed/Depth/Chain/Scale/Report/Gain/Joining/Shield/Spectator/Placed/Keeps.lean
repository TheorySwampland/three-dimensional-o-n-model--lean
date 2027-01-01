module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Pair

/-! Integrate a mass on the free slots. A substitution only has to preserve the tests supported by that mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery (Exterior Outside)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed Valid)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq product_normal)
open Letter.Period.Magnetic.Recovery.Full (socket socket_nodes)
open Mark.Tree (nodes nodes_join mem_nodes)
open Network.Flow.Slot (Mass Local)
open Precision
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    {L : Layout F u v n} {H : Layout F q u k}
    {D : Set Item} {W : Flow.Family}

open Slot (price price_pos)
open Letter.Period.Magnetic.Initial (swap Good Polynomial Admissible)
open Letter.Period.Magnetic.Initial.Window (integrate encoded)
open QFTInfra.Foundation (Config)
variable (hA : 1 ≤ F.protect) (hv : v < 1/2) (θ : Wide) (o : F.Tables)

variable (M : Mass F v)

def outer : Mass F v →L[ℝ] ℝ :=
  (N.eval _).flip (N.average M (N.pre Prod.swap measurable_swap (pair hA hv θ o)))

theorem tested : Tested (outer hA hv θ o M) := ⟨_,fun _ => rfl⟩

theorem outer_eq (Y : Mass F v) : outer hA hv θ o M Y =
    N.eval _ M (N.average Y (pair hA hv θ o)) := by
  rw [← N.eval_product,Letter.Period.Magnetic.Initial.swap]
  rfl

theorem atom (x : Slot.Local F v) (Y : Mass F v) :
    N.eval _ (Slot.point θ x) (N.average Y (pair hA hv θ o)) =
      Visit.test θ o hA hv x.val Y := by
  rw [Slot.point,map_smul,_root_.smul_apply,N.eval_dirac,N.average_apply,
    slice hA hv θ o x,map_smul,smul_smul,mul_inv_cancel₀ (price_pos _ _ _).ne',one_smul]
  rfl

def Keeps (D : Set Item) (R : Mass F v →L[ℝ] ℝ) :=
  ∀ X Y, (∀ w : Slot.Local F v, (∀ i, w.val.2 i ∈ D) →
    Visit.test θ o hA hv w.val X = Visit.test θ o hA hv w.val Y) → R X = R Y

variable {r Δ : ℝ} (g : Letter.Period.Magnetic.Initial.Layout F v r)
    (p : Polynomial r) (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)

def In (D : Set Item) : Prop :=
  ∀ x : Config 2 p.n, Good r x → (∀ i, p.test (p.color i) (x i) ≠ 0) →
    ∀ i, (g.diagram p.color x).val.2 i ∈ D

theorem keeps (h : In g p D) :
    Keeps hA hv θ o D (outer hA hv θ o (p.mass g hw)) := by
  intro X Y he
  rw [outer_eq,outer_eq,← sub_eq_zero,← map_sub]
  refine (Probe.evaluate θ g p hw _ (fun _ => 0) ?_).trans ?_
  · intro x hx hn
    rw [map_sub,atom,atom,he _ (h x hx hn),sub_self,mul_zero]
  simp only [integrate,Letter.Period.Magnetic.Initial.Window.density,zero_mul,
    MeasureTheory.integral_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
