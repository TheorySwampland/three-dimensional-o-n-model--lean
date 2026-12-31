module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy
import Mathlib.Tactic.Positivity

/-! The very same parent transfer that gives the partition
identity satisfies the real derivative estimates on the doubled ball. -/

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

variable {p : ∀ j, E → P j} {R : ℝ}

theorem disk (h : r.Decoded K Y) (hy : BySite T Y)
    (hb : 0 ≤ B) (hp : ∀ x, ‖x‖ ≤ 5*R → ∀ j ∈ r.domain, AnalyticAt ℂ (p j) x)
    (hc : ∀ x, ‖x‖ ≤ 5*R → Nonempty (r.Ledger U N d l Y (fun j => K j (p j x)) B)) :
    Cauchy.Disk (fun x => r.decode Y (fun j => K j (p j x))) (5*R) (2*(2*B)) := by
  refine ⟨by positivity,fun x hx => r.holomorphic h (hp x hx),fun x hx => ?_⟩
  obtain ⟨b⟩ := hc x hx
  exact r.bound b hy

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace F]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

theorem regular (h : r.Decoded K Y) (hy : BySite T Y)
    (hr : 0 < R) (hb : 0 ≤ B)
    (hp : ∀ x, ‖x‖ ≤ 5*R → ∀ j ∈ r.domain, AnalyticAt ℂ (p j) x)
    (hc : ∀ x, ‖x‖ ≤ 5*R → Nonempty (r.Ledger U N d l Y (fun j => K j (p j x)) B))
    (ι : V →L[ℝ] E) (π : F →L[ℝ] W) (hi : ‖ι‖ ≤ 1) (hπ : ‖π‖ ≤ 1) :
    let f := fun x => r.decode Y (fun j => K j (p j x))
    Tuning.Regular (fun v => π (f (ι v))) (fun v => Cauchy.compress ι π (fderiv ℂ f (ι v)))
      R (Cauchy.price R (2*(2*B))) :=
  (Cauchy.regular hr (r.disk h hy hb hp hc) ι π hi hπ).1

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
