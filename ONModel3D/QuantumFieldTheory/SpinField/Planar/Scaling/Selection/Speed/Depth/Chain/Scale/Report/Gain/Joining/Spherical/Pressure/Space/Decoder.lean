module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Initial

/-! The decoder of a connected component lands on a single
support. Its injection preserves the operator norm estimate. -/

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

open Fusion
variable [Fintype h.X] {d' : Canvas h.X}
    {G' : Finset h.X → Type}
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]

structure Decoder (d' : Canvas h.X) (s : r.Sizing id d (D*(5*R)) B)
    (P : J → Type) [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    (G' : Finset h.X → Type)
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)] where
  live : d'.live = h.S
  K : ∀ j, P j → g.A
  Y : ∀ i, g.A →+ G' i
  π : ↥(d'.space ℂ G') →L[ℝ] W
  contract : ‖π‖ ≤ 1
  packet : ∀ t ∈ sets h.H r.domain r.site, (lift (blocks F) r.label).Allowed t →
    ∃ f : ContinuousMultilinearMap ℂ (fun j : t => P j.val) (G' (t.biUnion r.site)),
      (∀ x : ∀ j, P j, Y (t.biUnion r.site) (∏ j ∈ t, K j (x j)) = f (fun j => x j.val)) ∧
      ‖f‖ ≤ exp ((s.α+1)*((∑ j ∈ t, s.l j : ℕ):ℝ))

namespace Decoder

variable (b : Decoder d' s P G')

omit [Fintype g.X] in
theorem site : Registration.BySite h.S (d'.decode ℂ G' b.Y) := by
  rw [← b.live]
  exact d'.by_site ℂ G' b.Y

omit [Fintype g.X] in
theorem priced : r.Priced b.K (d'.decode ℂ G' b.Y) s.α s.l := by
  intro t ht ha
  obtain ⟨f,hf,hb⟩ := b.packet t ht ha
  let L := d'.inject ℂ G' (t.biUnion r.site)
  have he : t.biUnion r.site ∈ d'.live := b.live.symm ▸ r.support t ht
  have hl : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (d'.inject_norm ℂ G' _ he x).le
  refine ⟨L.compContinuousMultilinearMap f,fun x => ?_,?_⟩
  · exact congrArg L (hf x)
  refine (L.norm_compContinuousMultilinearMap_le f).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans hb

end Decoder

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
