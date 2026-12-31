module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Record
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Constructions

/-! Only compatible products need a multilinear realization in the
normed space. The auxiliary algebra itself need not carry a topology. -/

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

variable (r : Registration G S H T J)

def Decoded (K : ∀ j, P j → A) (Y : Finset X → A →+ F) : Prop :=
  ∀ t ∈ sets H r.domain r.site, (lift G r.label).Allowed t →
    ∃ f : ContinuousMultilinearMap ℂ (fun j : t => P j.val) F,
      ∀ x : ∀ j, P j, Y (t.biUnion r.site) (∏ j ∈ t, K j (x j)) = f (fun j => x j.val)

theorem part_analytic (h : r.Decoded K Y)
    {p : ∀ j, E → P j} (hp : ∀ j ∈ r.domain, AnalyticAt ℂ (p j) z)
    {t : Finset J} (ht : t ∈ sets H r.domain r.site) :
    AnalyticAt ℂ (fun x => Y (t.biUnion r.site)
      (compatibleProduct (lift G r.label) (fun j => K j (p j x)) t)) z := by
  by_cases he : (lift G r.label).Allowed t
  · obtain ⟨f,hf⟩ := h t ht he
    have hs : t ⊆ r.domain := mem_powerset.mp (mem_filter.mp ht).1
    simp only [compatibleProduct,ite_eq_left he,hf]
    exact f.analyticAt.comp (AnalyticAt.pi (f := fun j : t => p j.val)
      (fun j => hp _ (hs j.property)))
  simp only [compatibleProduct,ite_eq_right he]
  exact analyticAt_const

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
