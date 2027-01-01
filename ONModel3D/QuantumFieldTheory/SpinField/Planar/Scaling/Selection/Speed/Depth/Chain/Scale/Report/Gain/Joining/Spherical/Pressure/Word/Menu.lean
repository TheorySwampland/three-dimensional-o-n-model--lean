module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Decoder

/-! A common alphabet records each second-stage label exactly once. Its packet bounds allow an exponential reserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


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
    {v : Space.Vacuum g c a ι d N D} {p : Space.Vacuum.Parameters (g := g) N D R C L}

open Fusion
variable [Fintype h.X] {d' : Canvas h.X}
    {G' : Finset h.X → Type}
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]


open Space (Decoder)

structure Menu (d' : Canvas h.X) (s : r.Sizing id d (D*(5*R)) B)
    (P : J → Type) [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    (G' : Finset h.X → Type)
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)] where
  τ : Type
  alphabet : g.A ≃ₐ[ℂ] MvPolynomial τ ℂ
  embed : (Σ j, P j) ↪ τ
  live : d'.live = h.S
  π : ↥(d'.space ℂ G') →L[ℝ] W
  contract : ‖π‖ ≤ 1
  part : ∀ t : Finset J, ContinuousMultilinearMap ℂ (fun j : t => P j.val) (G' (t.biUnion r.site))
  price : ∀ t ∈ sets h.H r.domain r.site, (lift (blocks F) r.label).Allowed t →
    ‖part t‖ ≤ exp (s.α*((∑ j ∈ t, s.l j : ℕ):ℝ))

namespace Menu

variable (m : Menu d' s P G')

def key (j : J) (x : P j) : g.A := m.alphabet.symm (slot m.embed j x)
def combine (i : Finset h.X) : g.A →+ G' i :=
  (packet m.embed r.site m.part i).comp m.alphabet.toAlgHom.toRingHom.toAddMonoidHom

omit [Fintype g.X] in
theorem empty (j : J) : m.key j 0 = 0 := by rw [key,slot_zero,map_zero]

omit [Fintype g.X] in
theorem measured (t : Finset J) (x : ∀ j, P j) :
    m.combine (t.biUnion r.site) (∏ j ∈ t, m.key j (x j)) = m.part t (fun j => x j.val) := by
  change packet m.embed r.site m.part _ (m.alphabet (∏ j ∈ t, m.key j (x j))) = _
  rw [map_prod]
  simp only [key,AlgEquiv.apply_symm_apply]
  exact packet_prod m.embed r.site m.part t x

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
