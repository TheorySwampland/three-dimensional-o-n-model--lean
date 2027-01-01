module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Clipping
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Widen


/-! Test an elementary response in a single local slot. The cutoff is common to all children and the subtraction counts only legs of the inserted word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open Filter MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
open Placement (Layout place stack)
open Flow.Slot (Mass point)
open Word (Data Rule Simple Recognizes)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n k : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} {q u v s : ℝ} {η : Wide} {a : Spacing}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (L : Layout F u u k) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)

structure Atom (v : ℝ) (P : Family → Jet ℂ n) (P₁ : Probes n F u)
    (D : Data n) (x : Flow.Slot.Local F q) (Y : Values n (Mass F u)) : Prop where
  plain : Plain x.val
  cost : ∀ O, Exterior F u O → Plain O →
    Tendsto (D.cost P (join O x.val) x.val.1 (cube v))
      (𝓝[>] 0) (𝓝 (pair (P₁ O) Y))

theorem count_stack (w : Fin k → Family) :
    (stack w).1 = ∑ i, (w i).1 := by
  induction k with
  | zero => simp [stack,Placement.empty]
  | succ k ih =>
    rw [stack,Fin.sum_univ_succ]
    exact congrArg ((w 0).1 + ·) (ih (fun i => w i.succ))

theorem count (x : Fin k → Flow.Slot.Local F u) :
    (L.assemble x).val.1 = ∑ i, (x i).val.1 :=
  count_stack (L.families x)

theorem subtraction (w : Family) (c : Fin k → ℕ) (t : ℝ) :
    D.subtraction P w (∑ i, c i) t = ∑ i, D.subtraction P w (c i) t := by
  rw [Data.subtraction,Finset.sum_smul,map_sum]
  rfl

include r in
theorem transport {w z : Family} (hw : Valid F w) (hz : Valid F z)
    (hw₀ : Plain w) (b : Sphere) (hb : ∃ j : ℤ, b.2.val = F.period ^ j)
    (he : (nodes w).image (act b) = nodes z)
    (m : ℕ) (v : ℝ) {t : ℝ} (ht : 0 < t) :
    D.cost P w m (cube v) t = D.cost P z m (Metric.ball b.1 (b.2.val*v)) t := by
  obtain ⟨j,hj⟩ := hb
  have hw' : Valid F (place b.1 b.2 w) :=
    ⟨Placement.legal_place _ _ hw.1,Placement.tuned_place _ _ hj hw.2⟩
  have hx := Word.reorders r.fit hw' hz ((Initial.Place.nodes b w).trans he)
  have hi := Mark.plain_interior r.fit hw.1 hw₀
  have h₁ : D.clipped (place b.1 b.2 w) t = D.clipped z t :=
    funext (Word.clipped_exchange r hx t)
  rw [Data.cost,Data.cost,← h₁,Word.child_integral r hi _ _ _ ht,
    Data.subtraction,Data.subtraction,r.low b w z hw hz he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Echo
end
