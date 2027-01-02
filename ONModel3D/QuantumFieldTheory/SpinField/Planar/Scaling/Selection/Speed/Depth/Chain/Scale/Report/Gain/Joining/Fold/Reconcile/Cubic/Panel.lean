module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Mark

/-! Sum over the transported terminal records, taking the product of the signed
leg factors before extracting any coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Finset Reference PowerSeries WordJet
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field.Symmetry (Compatible)
open Chain.Scale.Report.Gain.Carrier.Spin (carry)
open Survey (Index shell sites panel)
open Profile (test test_graded)
open Expense (Same)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Expansion ℕ A X}
    {s j k m G H : ℕ} {K : Channel (width m) A} {μ : Fin 2 → A → ℝ}
    {a : Group3} {w w' : List Signal.Mark} (p : Matching a w w')

variable (hc : Meet.Mixing.Interior K) (hk : Compatible β K) (hμ : Colored β μ)
    (h : Transport β a U s j k (sites K (shell m G H) w) (sites K (shell m G H) w'))
include hc hk hμ h

set_option maxHeartbeats 1200000 in
theorem Matching.leg (o : Survey.Record (shell m G H) w A) (i : Index w) (x : X) :
    Same k ((panel K (shell m G H) μ w').leg (test U s (-(j:ℤ))) (p.record β m G H o) (p.order i) x)
      (C (a.2.sign (w.get i).2.2) * (panel K (shell m G H) μ w).leg (test U s (-(j:ℤ))) o i x) := by
  refine Cubic.leg (T := panel K (shell m G H) μ w) (T' := panel K (shell m G H) μ w')
    (g := test U s (-(j:ℤ))) (g' := test U s (-(j:ℤ))) (o := o)
    (o' := p.record β m G H o) (i := i) (i' := p.order i)
    (test_graded U s (-(j:ℤ))) (test_graded U s (-(j:ℤ))) ?_ ?_ ?_ x
  · exact h.plain _ _ (p.margin hc hk o i)
  · exact h.fixed _ _ (p.reference i)
  refine h.moved _ _ _ (fun ω => ?_)
  change Survey.margin K (shell m G H) w' (p.record β m G H o) (p.order i) (fun z => carry β a ω z.val) *
    Survey.marker K (shell m G H) μ w' (p.order i) (fun z => carry β a ω z.val) =
    _ * (Survey.margin K (shell m G H) w o i (fun z => ω z.val) * Survey.marker K (shell m G H) μ w i (fun z => ω z.val))
  rw [p.margin hc hk,p.marker hμ,mul_left_comm]

set_option maxHeartbeats 1500000 in
theorem Matching.series (p : Matching a w w') (x : X) :
    Same k ((panel K (shell m G H) μ w').series (test U s (-(j:ℤ))) x) (C (sign a w) * (panel K (shell m G H) μ w).series (test U s (-(j:ℤ))) x) := by
  have value (u : List Signal.Mark) :
      (panel K (shell m G H) μ u).series (test U s (-(j:ℤ))) x =
        ∑ o : Survey.Record (shell m G H) u A, (test U s (-(j:ℤ))) (Survey.joint K (shell m G H) u o) x *
          ∏ i : Index u, (panel K (shell m G H) μ u).leg (test U s (-(j:ℤ))) o i x := rfl
  rw [value,value,mul_sum]
  intro d hd
  simp only [map_sum]
  symm
  refine Fintype.sum_equiv (p.record β m G H) _ _ fun o => ?_
  rw [mul_left_comm (C (sign a w))]
  symm
  have hp : Same k (∏ i : Index w', (panel K (shell m G H) μ w').leg (test U s (-(j:ℤ))) (p.record β m G H o) i x)
      (C (sign a w) * ∏ i : Index w, (panel K (shell m G H) μ w).leg (test U s (-(j:ℤ))) o i x) := by
    rw [← Equiv.prod_comp p.order (fun i => (panel K (shell m G H) μ w').leg (test U s (-(j:ℤ))) (p.record β m G H o) i x),
      sign,map_prod,← prod_mul_distrib]
    exact product _ _ _ (fun i => p.leg hc hk hμ h o i x)
  exact (h.plain _ _ (p.joint hc hk o) x).mul hp d hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
