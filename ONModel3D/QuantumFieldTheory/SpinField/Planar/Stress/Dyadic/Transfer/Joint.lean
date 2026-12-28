module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Survey

/-! A common separation hypothesis controls both long interactions and
changes of the affine score after an insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r L : ℕ} {d E D : ℝ}

theorem inputAt_of_sector (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hr : 6 * N.reach ≤ r) (hM : ∀ b, 65536 ≤ N.depth b)
    (hE : 0 ≤ E) (hd : 2 * E ≤ d)
    (hsch : ∀ b, Chain.Report.Schedule ν W N.k (N.length b) D L)
    (hv : Chain.Variation.ModestAt W N.k (L : ℝ))
    (hexp : ∀ b, N.depth b ≤ Real.exp (L : ℝ))
    (hcount : ∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ))
    (hs : ∀ ω k, N.anchor ω k = 0 → N.SectorTV W ν r ω k E) :
    N.InputAt W ν r L d E :=
  N.inputAt_of_survey W hν hc hr hM hE hd hcount
    (fun _ k ha _ hS j => N.survey_central W hc hr ha hS j
      (hsch k.1) hv (hexp k.1)) hs
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
