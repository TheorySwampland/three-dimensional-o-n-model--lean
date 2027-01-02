module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Matrix
import Mathlib.Analysis.Analytic.Constructions

/-! A finite matrix expansion gives the coefficient of the mixed product tested on any arm. Only the two scalar factors need differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Finset Network PowerSeries
open Reconcile.Projection (jet jet_sum jet_mul coeff_jet)

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : FormalMultilinearSeries ℝ X (Ladder κ)} {q : FormalMultilinearSeries ℝ X (Dual κ)}
    {f : X → Ladder κ} {g : X → Dual κ} {n i : ℕ}

set_option maxHeartbeats 1600000

theorem convolution (hf : Tested f p n) (hg : Tested g q n)
    (L : Ladder ι →L[ℝ] ℝ) (hi : i ≤ n) (x : X) :
    jetValue (fun z => L (multiply B (f z) (g z))) i x =
      ∑ t ∈ range (i+1), L (multiply B (p t (fun _ => x)) (q (i-t) (fun _ => x))) := by
  let e := fun a : κ × κ => Flow.entry a.1 a.2
  let b := fun a : κ × κ => L.comp ((multiply B).flip (Flow.cell a.1 a.2))
  have he (M : Ladder κ) (D : Dual κ) :
      L (multiply B M D) = ∑ a : κ × κ, b a M * e a D := by
    have hh := congrArg (L.comp (multiply B M)) (Flow.Cut.matrix_expansion D).symm
    refine hh.trans ?_
    rw [map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  let h := fun (a : κ × κ) (z : X) => b a (f z) * e a (g z)
  have h₁ (a) : AnalyticAt ℝ (b a ∘ f) 0 := ((b a).analyticAt _).comp hf.regular
  have h₂ (a) : AnalyticAt ℝ (e a ∘ g) 0 := ((e a).analyticAt _).comp hg.regular
  simp only [he]
  rw [← coeff_jet,jet_sum (F := h) (fun a => (h₁ a).mul (h₂ a)),map_sum,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have ht : jet (h a) x = jet (b a ∘ f) x * jet (e a ∘ g) x := jet_mul (h₁ a) (h₂ a) x
  rw [ht,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun t ht => ?_
  rw [coeff_jet,coeff_jet,hf.value _ _ ((Nat.le_of_lt_succ (mem_range.mp ht)).trans hi),
    hg.value _ _ ((Nat.sub_le _ _).trans hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
