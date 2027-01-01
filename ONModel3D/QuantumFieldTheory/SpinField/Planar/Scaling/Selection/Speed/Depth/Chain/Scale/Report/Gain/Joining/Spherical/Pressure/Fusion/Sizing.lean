module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Fee

/-! The fixed geometry and operator fees for both contact tests.
One scale factor per source atom pays for the change of support. -/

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

structure Sizing (r : Registration (blocks E) (Translation.Vacuum.next E G S) H T J)
    (U : I → Finset X) (d : I → ℕ) (B D : ℝ) where
  parent : X → Y
  near : Y → Finset Y
  far : Y → Finset Y
  l : J → ℕ
  fee : J → ℝ
  C : ℝ
  R : ℝ
  α : ℝ
  positive : 0 ≤ R
  lower : 0 ≤ D
  upper : 2*D ≤ 1
  children : ∀ y, ∃ t : Finset X, (∀ x, parent x = y → x ∈ t) ∧
    t.card * (R*(C+4*B)) ≤ D
  contact : ∀ i ∈ atoms G S, ∀ j ∈ atoms G S, E.clash i j →
    ∃ x ∈ projected U parent i, ∃ y ∈ near x, y ∈ projected U parent j
  nearby : ∀ x, (near x).card * D ≤ 1
  inside : ∀ j ∈ r.domain, r.site j ⊆ (r.label j).biUnion (projected U parent)
  allocate : ∀ t ∈ Translation.Vacuum.next E G S,
    ∑ j ∈ fiber r.domain r.label t, fee j * exp ((α+2)*(l j:ℝ)) ≤
      exp ((∑ i ∈ t, degree d i : ℕ):ℝ)
  cover : ∀ x y, H.clash x y → y ∈ far x
  capacity : ∀ x, (far x).card * (2*D) ≤ 1
  size : ∀ i ∈ r.domain, (r.site i).card ≤ l i

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
