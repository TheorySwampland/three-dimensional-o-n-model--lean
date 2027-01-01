module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Sizing
import Mathlib.Tactic.Linarith

/-! Build the two connected-component estimates directly from the
local scalar bound and the centered child activities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion


open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {I X Y J A F : Type}
    [CommSemiring A] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {G : Gas I} {S : Finset I} {U : I → Finset X} {d : I → ℕ}
    {E : Gas (Atom I)} {H : Gas Y} {T : Finset (Finset Y)}
    {N : X → Finset X} {a : I → ℂ} {rank : I → ℕ}
    {K : ∀ j, P j → A} {out : Finset Y → A →+ F}
    {B D : ℝ}

namespace Registration

variable {r : Registration (blocks E) (Translation.Vacuum.next E G S) H T J}

namespace Sizing

variable (s : r.Sizing U d B D)

def Initial (a : I → ℂ) (rank : I → ℕ) (p : ∀ j, P j) : Prop :=
  ∃ W : I → ℝ, (∀ i, 0 ≤ W i) ∧
    (∀ x, ∑ i ∈ S with x ∈ U i, W i * exp (2*(d i:ℝ)) ≤ s.C) ∧
    ∀ j ∈ r.domain, ‖p j‖ ≤ s.fee j * ∏ i ∈ r.label j,
      (s.R * weight G rank a W i)

theorem ledger {p : ∀ j, P j} (h : Local G S U N d B a)
    (hr : Set.InjOn rank ↑S) (hi : s.Initial a rank p)
    (hy : r.Priced K out s.α s.l) :
    Nonempty (r.Ledger (projected U s.parent) s.far (degree d) s.l out
      (fun j => K j (p j)) D) := by
  obtain ⟨W,hw,hc,hp⟩ := hi
  have hb := budget h hr hw hc s.R s.positive s.children s.contact s.nearby s.lower
    (by linarith only [s.upper])
  exact ⟨r.ledger hb s.upper s.inside hp s.allocate s.cover s.capacity s.size hy⟩

end Sizing

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
