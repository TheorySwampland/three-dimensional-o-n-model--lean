module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Reach

/-! The full ledger follows from geometry, single-label fees and
operator norms. No bound on an assembled nonlinear map is assumed. -/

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

def ledger (h : Budget G S U d w B)
    (hs : 2*B ≤ 1)
    (hP : ∀ j ∈ r.domain, r.site j ⊆ (r.label j).biUnion U)
    (hp : ∀ j ∈ r.domain, ‖p j‖ ≤ cost j * ∏ i ∈ r.label j, w i)
    (hc : ∀ t ∈ pieces G S, ∑ j ∈ fiber r.domain r.label t,
      cost j * exp ((α+2)*(l j:ℝ)) ≤ exp ((∑ i ∈ t, d i : ℕ):ℝ))
    (hn : ∀ x y, H.clash x y → y ∈ N x)
    (hb : ∀ x, (N x).card * (2*B) ≤ 1)
    (hl : ∀ i ∈ r.domain, (r.site i).card ≤ l i)
    (hy : r.Priced K Y α l) :
    r.Ledger U N d l Y (fun j => K j (p j)) B where
  w := w
  v := scaled p α l
  budget := h
  small := hs
  nonneg _ := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  side := hP
  assigned := r.allocation h.nonneg hp hc
  contact := hn
  adjacent := hb
  size := hl
  packet := r.estimate hy p

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
