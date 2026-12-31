module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Holomorphic

/-! The physical norm of a packet is controlled by the largest
occupied-site sum. Use this norm after both registration stages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion


open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {I X E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Gas I} {S : Finset I} {rank : I → ℕ}
    {U : I → Finset X} {N : X → Finset X} {d : I → ℕ} {B : ℝ}
    {a : E → I → ℂ} {z : E}

variable {J A F : Type} [CommSemiring A] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {H : Gas X} {T : Finset (Finset X)}
    {Y : Finset X → A →+ F} {K : ∀ j, P j → A}

namespace Registration

variable {l : J → ℕ} {d : I → ℕ} {U : I → Finset X} {N : X → Finset X}
    (r : Registration (blocks G) (pieces G S) H T J)

structure Ledger (U : I → Finset X) (N : X → Finset X) (d : I → ℕ) (l : J → ℕ)
    (Y : Finset X → A →+ F) (Z : J → A) (B : ℝ) where
  w : I → ℝ
  v : J → ℝ
  budget : Budget G S U d w B
  small : 2*B ≤ 1
  nonneg : ∀ j, 0 ≤ v j
  side : ∀ j ∈ r.domain, r.site j ⊆ (r.label j).biUnion U
  assigned : ∀ t ∈ pieces G S, ∑ j ∈ fiber r.domain r.label t,
    v j * exp (2*(l j:ℝ)) ≤ componentCost w d t
  contact : ∀ x y, H.clash x y → y ∈ N x
  adjacent : ∀ x, (N x).card * (2*B) ≤ 1
  size : ∀ i ∈ r.domain, (r.site i).card ≤ l i
  packet : ∀ t ∈ sets H r.domain r.site,
    (lift (blocks G) r.label).Allowed t →
    ‖Y (t.biUnion r.site) (∏ j ∈ t, Z j)‖ ≤ componentCost v l t

def BySite (T : Finset (Finset X)) (Y : Finset X → A →+ F) : Prop :=
  ∀ b ≥ 0, ∀ v : Finset X → A, (∀ x : X, ∑ s ∈ T with x ∈ s, ‖Y s (v s)‖ ≤ b) →
    ‖∑ s ∈ T, Y s (v s)‖ ≤ b

omit [NormedSpace ℂ F] in
theorem bound {Z : J → A} (h : r.Ledger U N d l Y Z B) (hy : BySite T Y) :
    ‖r.decode Y Z‖ ≤ 2*(2*B) :=
  hy _ (mul_nonneg zero_le_two (mul_nonneg zero_le_two h.budget.lower)) (r.result Z)
    (r.expense h.budget h.small h.nonneg h.side h.assigned h.contact h.adjacent h.size Z Y
      h.packet)

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
