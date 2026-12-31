module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Exterior

/-! Read a mixed marked level through a scalar trace. The factor
compensating the three-dimensional radial decay has exponent n+1. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Mark
open Slot (Room Placement Local)
open scoped Classical

variable {κ κ' ι J : Type} [CommRing J] [Algebra ℝ J] [Fintype ι] [Fintype κ]
    {F : Frame κ} {H : Frame κ'} {q γ : ℝ} {u : Wide} (h : Room F q u γ)
    {L : Mark.Space J →ₗ[J] J} {D : Module.End J (κ → J)} {hd : ∀ y, gram F L (D y) = y}
    {U : Local F q → Mark.Space J} {p : Placement F q}
    (t : Trace ι J) (o : F.Tables) {x : (ι → ℝ) → Table.Map F.Tone}

theorem trace_advance (hx : AnalyticAt ℝ x 0)
    (hs : ∀ i, Linked L p (panel F L D hd) (t.diagram o u x) U
      (H.topWord i Frame.unit.2) (view L (H.topWord i Frame.unit.2))) (i : κ') (j : κ) (n : ℕ) :
    t.take (fun z => exterior H h o (x z) (h.advance n (p.column u (Pi.single j 1))) i) =
      (algebraMap ℝ J γ)^(n+1) * row H L i ((panel F L D hd).marked n (column F J j)) := by
  let f (k : Fin H.ends.count × Fin F.ends.count) :=
    join (H.topWord k.1 Frame.unit.2) (Slot.arm F n (F.lowWord k.2))
  let c (k : Fin H.ends.count × Fin F.ends.count) := H.ends.left i k.1 * F.ends.right j k.2
  have ht : AnalyticAt ℝ (fun z => ∑ k, c k * datum o u x (f k) z) 0 :=
    Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (datum_analytic o u hx (f k))
  have he (z) : exterior H h o (x z) (h.advance n (p.column u (Pi.single j 1))) i =
      γ^(n+1) * ∑ k, c k * datum o u x (f k) z := by
    rw [exterior_advance,Fintype.sum_prod_type]
    rfl
  simp only [he]
  rw [t.const_mul _ ht,map_pow,t.weighted_diagram o u hx c f]
  exact congrArg (_ * ·) (mixed_level hs i j (n+1)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
