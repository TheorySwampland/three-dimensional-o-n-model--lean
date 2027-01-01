module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Source

/-! A registered object is assembled from the admissible centered
atoms by a single multilinear map. Inadmissible objects vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ}
    {ι : V →L[ℝ] ↥(c.space ℂ G)}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Vacuum g c a ι d N D} {p : Vacuum.Parameters (g := g) N D R C L}

structure Label (v : Vacuum g c a ι d N D) (p : Vacuum.Parameters (g := g) N D R C L)
    (s : r.Sizing id d (D*(5*R)) B)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : J → Type) [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)] where
  Y : ∀ i, G i →L[ℂ] E
  unit : E
  norm : ‖unit‖ ≤ 1
  A : ℝ
  nonneg : 0 ≤ A
  read : ∀ i ∈ c.live, ‖Y i‖ * exp (2*(d i:ℝ)) ≤ A
  center : (A + D * ‖unit‖) * (5*R) ≤ s.C
  map : ∀ j, ContinuousMultilinearMap ℂ (fun _ : r.label j => E) (P j)
  fee : ∀ j ∈ r.domain, 0 ≤ s.fee j
  cost : ∀ j ∈ r.domain, ‖map j‖ ≤ s.fee j * s.R^(r.label j).card

namespace Label

variable (b : Label v p s E P)

def run (j : J) (z : ↥(c.space ℂ G)) : P j :=
  if admitted g.G g.S (r.label j) then
    b.map j (fun i => v.atom p b.Y b.unit i.val z) else 0

theorem analytic {z : ↥(c.space ℂ G)} (hz : ‖z‖ ≤ 5*R) (j : J) :
    AnalyticAt ℂ (b.run j) z := by
  by_cases ha : admitted g.G g.S (r.label j)
  · unfold run
    simp only [ite_eq_left ha]
    exact Fusion.multilinear_analytic (p := v.atom p b.Y b.unit)
      (fun i hi => v.analytic_atom p b.Y b.unit hz (ha.subset hi)) _
  unfold run
  simp only [ite_eq_right ha]
  exact analyticAt_const

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
