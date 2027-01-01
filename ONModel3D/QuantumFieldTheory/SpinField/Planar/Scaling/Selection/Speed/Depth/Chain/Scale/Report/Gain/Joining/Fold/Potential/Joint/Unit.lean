module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Product

/-! Test the inserted step at the given observable and the unit observable, with and without the fine insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d r : ℕ} {A B D E : ℝ}


variable {K : X → Law Y} {W : X → Direction} {T : Y → Direction} {v : Y → ℝ}

def Sends (p : Law X) (K : X → Law Y) (q : Law Y)
    (U W : X → Direction) (T : Y → Direction) (k : ℕ) (E : ℝ) (g : X → Direction) (v : Y → ℝ) :=
  ∀ d ≤ k, |coeff d (reading p U (fine K g v)) -
      coeff d (reading q T (coarse p K W g v))| ≤ E

theorem reverse_unit (p : Law X) (K : X → Law Y) {W : X → Direction}
    (hW : ∀ x, constantCoeff (W x) = 1) :
    reverseStep p K W (fun _ => 1) = fun _ => 1 := by
  funext y
  have h₁ : constantCoeff (average univ (p.posterior K y).mass W) = 1 := by
    simp only [average,map_sum,map_mul,constantCoeff_C,hW,mul_one]
    exact (p.posterior K y).total
  simp only [reverseStep,mul_one]
  exact PowerSeries.mul_inv_cancel _ (by rw [h₁]; exact one_ne_zero)

theorem Sends.unit (h : Sends p K q U W T k E g (fun _ => 1)) :
    testNorm k 1 (reading p U g - reading q T (reverseStep p K W g)) ≤ ((k:ℝ)+1)*E := by
  have he := of_coeff h
  unfold fine coarse blockMean at he
  simpa only [fine,coarse,blockMean,Law.mean_const,map_one,mul_one] using he

theorem Sends.empty (h : Sends p K q U W T k E (fun _ => 1) v)
    (hW : ∀ x, constantCoeff (W x) = 1) :
    testNorm k 1 (reading p U (fun x => C ((K x).mean v)) - reading q T (fun y => C (v y))) ≤
      ((k:ℝ)+1)*E := by
  have he := of_coeff h
  unfold fine coarse blockMean at he
  simpa only [fine,coarse,blockMean,one_mul,reverse_unit p K hW] using he

theorem send (hu : Measures p k r A U) (hg : BoundedJet p k r B g)
    (hv : ∀ y, |v y| ≤ 1) (hW : ∀ x, constantCoeff (W x) = 1)
    (h : Sends p K q U W T k E g v)
    (h₀ : Sends p K q U W T k E (fun _ => 1) (fun _ => 1))
    (h₁ : Sends p K q U W T k E g (fun _ => 1))
    (h₂ : Sends p K q U W T k E (fun _ => 1) v) :
    testNorm k 1 (covariance p U (fun x => (K x).mean v) g -
      covariance q T v (reverseStep p K W g)) ≤ price A B (((k:ℝ)+1)*E) := by
  have hz := h₀.unit
  rw [reverse_unit p K hW] at hz
  exact compare hu hg (fun x => (K x).abs_mean_bound hv)
    (of_coeff h) hz h₁.unit (h₂.empty hW)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
