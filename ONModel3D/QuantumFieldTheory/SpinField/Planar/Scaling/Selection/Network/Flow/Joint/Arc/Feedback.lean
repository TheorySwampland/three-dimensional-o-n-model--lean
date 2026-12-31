module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Dual

/-! Feedback in the coordinates selected by the detector.
The stationary period uses the product of the detector and
unmarked column matrices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period Letter.Period.Magnetic.Germ
open Change (array array_read)
open Chart (back analytic_comp)
open Filter Module
open scoped Matrix Topology

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Basis ι ℝ E) {J : (ι → ℝ) ≃L[ℝ] E}
    {P : (ι → ℝ) → (ι → ℝ) →L[ℝ] E} {N : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}
    (hp : AnalyticAt ℝ P 0) (hj : P 0 = J.toContinuousLinearMap)
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (W : Letter.Period.Metric.Change ι (Separated.Quotient Z M))
    {U : Matrix ι ι (Separated.Quotient Z M)}

private theorem composed {R : Type} [CommRing R] (B W : Letter.Period.Metric.Change ι R)
    (U T : Matrix ι ι R) (h : T * W.val = W.val * U) :
    Letter.Period.Metric.feedback (B * W) U = B.val * T * (B⁻¹).val := by
  change (B.val * W.val) * U * ((W⁻¹).val * (B⁻¹).val) = _
  rw [mul_assoc B.val,← h,← mul_assoc B.val T,mul_assoc (B.val * T),← mul_assoc W.val,
    W.mul_inv,one_mul]

private theorem initial {R : Type} [CommRing R] (f : Matrix ι ι R →+* Matrix ι ι ℝ)
    (A : Matrix ι ι R) (W : Letter.Period.Metric.Change ι R) (h : f A = f (W⁻¹).val) :
    f (A * W.val) = 1 := by
  rw [map_mul,h,← map_mul,W.inv_mul,map_one]

theorem feedback (hn : AnalyticAt ℝ N 0) (hw : array Z M N * W.val = W.val * U) (i j : ι) :
    Letter.Period.Metric.feedback (detector e Z M hp hj * W) U i j =
      sample Z M (fun z => e.equivFunL (P z (N z (back J (P z) (e j)))) i) := by
  let B := detector e Z M hp hj
  have hh : Letter.Period.Metric.feedback (B * W) U =
      array Z M (forward e P) * array Z M N * array Z M (backward e J P) :=
    composed (R := Separated.Quotient Z M) B W U (array Z M N) hw
  rw [hh,← compose Z M (forward_analytic e hp) hn,
    ← compose Z M (analytic_comp (forward_analytic e hp) hn) (backward_analytic e hp hj),
    array_read]
  apply Slot.Grid.congr
  refine Eventually.of_forall fun z => ?_
  change e.equivFunL (P z (N z (back J (P z) (e.equivFunL.symm (Pi.single j 1))))) i = _
  rw [basis_single]

theorem detector_base (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (h : ∀ i j, e.equivFunL (J (Pi.single j 1)) i =
      ((W⁻¹).val.map (Separated.residue hz)) i j) :
    (detector e Z M hp hj * W).val.map (Separated.residue hz) = 1 := by
  let ρ := (Separated.residue (M := M) hz).toRingHom
  have he : ρ.mapMatrix (array Z M (forward e P)) = ρ.mapMatrix (W⁻¹).val := by
    ext i j
    change Separated.residue hz (array Z M (forward e P) i j) = _
    rw [array_read,sample_zero,forward,hj]
    exact h i j
  change ρ.mapMatrix (array Z M (forward e P) * W.val) = 1
  exact initial (R := Separated.Quotient Z M) ρ.mapMatrix (array Z M (forward e P)) W he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
