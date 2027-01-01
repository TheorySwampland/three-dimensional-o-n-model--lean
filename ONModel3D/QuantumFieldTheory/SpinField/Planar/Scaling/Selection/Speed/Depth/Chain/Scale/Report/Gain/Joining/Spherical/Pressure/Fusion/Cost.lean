module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Allocation
import Mathlib.Tactic.Ring

/-! A bound on the norm of the local multilinear assembly map
pays for the parent support and the second connectivity estimate. -/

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

variable {w : I → ℝ} {cost : J → ℝ} {α : ℝ} {p : ∀ j, P j}

def Priced (K : ∀ j, P j → A) (Y : Finset X → A →+ F) (α : ℝ) (l : J → ℕ) :=
  ∀ t ∈ sets H r.domain r.site, (lift (blocks G) r.label).Allowed t →
    ∃ f : ContinuousMultilinearMap ℂ (fun j : t => P j.val) F,
      (∀ x : ∀ j, P j, Y (t.biUnion r.site) (∏ j ∈ t, K j (x j)) = f (fun j => x j.val)) ∧
      ‖f‖ ≤ exp ((α+1)*((∑ j ∈ t, l j : ℕ):ℝ))

theorem decoded (h : r.Priced K Y α l) : r.Decoded K Y := by
  intro t ht ha
  obtain ⟨f,hf,_⟩ := h t ht ha
  exact ⟨f,hf⟩

theorem estimate (h : r.Priced K Y α l) (p : ∀ j, P j)
    (t : Finset J) (ht : t ∈ sets H r.domain r.site)
    (ha : (lift (blocks G) r.label).Allowed t) :
    ‖Y (t.biUnion r.site) (∏ j ∈ t, K j (p j))‖ ≤ componentCost (scaled p α l) l t := by
  obtain ⟨f,hf,hb⟩ := h t ht ha
  rw [hf]
  refine ((f.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hb (prod_nonneg fun _ _ => norm_nonneg _))).trans_eq ?_
  have he : ∏ j : t, ‖p j.val‖ = ∏ j ∈ t, ‖p j‖ :=
    prod_attach t (fun j => ‖p j‖)
  rw [he,componentCost,add_mul,one_mul,Real.exp_add]
  simp only [scaled,Nat.cast_sum,mul_sum,Real.exp_sum,prod_mul_distrib]
  ring

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
