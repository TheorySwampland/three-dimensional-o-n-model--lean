module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Decode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Correction

/-! Holomorphic dependence survives the two finite sums over
first-stage labels and merged parent supports. -/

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

def decode (Y : Finset X → A →+ F) (v : J → A) :=
  ∑ s ∈ T, Y s (r.result v s)

theorem holomorphic (h : r.Decoded K Y)
    {p : ∀ j, E → P j} (hp : ∀ j ∈ r.domain, AnalyticAt ℂ (p j) z) :
    AnalyticAt ℂ (fun x => r.decode Y (fun j => K j (p j x))) z := by
  unfold decode
  refine analyticAt_fun_sum _ fun s _ => ?_
  simp only [result,merge,Translation.Vacuum.fold,map_sum]
  refine analyticAt_fun_sum _ fun t ht => ?_
  obtain ⟨hs,rfl⟩ := fiber_entry ht
  exact r.part_analytic h hp hs

end Registration

theorem multilinear_analytic {t : Finset I} {p : I → E → F}
    (h : ∀ i ∈ t, AnalyticAt ℂ (p i) z) {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : ContinuousMultilinearMap ℂ (fun _ : t => F) W) :
    AnalyticAt ℂ (fun x => L (fun i => p i.val x)) z :=
  L.analyticAt.comp (AnalyticAt.pi (f := fun i : t => p i.val) fun i => h _ i.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
