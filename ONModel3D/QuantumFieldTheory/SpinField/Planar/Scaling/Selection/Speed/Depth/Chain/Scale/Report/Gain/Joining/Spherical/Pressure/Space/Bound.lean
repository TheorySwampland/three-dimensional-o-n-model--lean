module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Label

/-! Separate the constant per atom from the full product so that
the same reserved fee is used in the connection estimate. -/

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

namespace Label

variable (b : Label v p s E P)

def w (z : ↥(c.space ℂ G)) :=
  Fusion.weight g.G (v.field p).rank (scalar c a z) (mass c b.Y a b.unit z)

theorem nonnegative (z : ↥(c.space ℂ G)) : ∀ i, 0 ≤ b.w z i :=
  Fusion.weight_nonneg fun _ => norm_nonneg _

theorem bound (z : ↥(c.space ℂ G)) {j : J} (hj : j ∈ r.domain) :
    ‖b.run j z‖ ≤ s.fee j * ∏ i ∈ r.label j, (s.R * b.w z i) := by
  rw [prod_mul_distrib,prod_const,← mul_assoc,run]
  have ht := prod_nonneg (s := r.label j) fun i _ => b.nonnegative z i
  split
  · refine ((b.map j).le_opNorm _).trans (mul_le_mul (b.cost j hj) ?_
      (prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (b.cost j hj)))
    rw [← prod_attach (r.label j) (b.w z)]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      v.norm_atom p b.Y b.unit b.norm z i.val
  rw [norm_zero]
  exact mul_nonneg (mul_nonneg (b.fee j hj) (pow_nonneg s.positive _)) ht

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
