module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Output
import Mathlib.Tactic.Ring

/-! The first coefficient of each formal magnetic entry is the
corresponding entry of the response to the normalized direction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open Chart Module
open Letter.Period.Magnetic (entry_readings read_entry)
open UniqueCFT.Rigidity.Arc (complexSeries QuotientRing)
open Letter.Period

variable {Ω G E ι : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Ω → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Table.Map Ω} {ρ K β : ℝ} [CompleteSpace G]
    (R : Response G c hc hm o 0 1 ρ K)
    {P : Table.Map Ω → G →L[ℝ] E} {J : G ≃L[ℝ] E}
    (b : Basis ι ℝ E) (hβ : 0 < β) (hb : β ≤ 1) (hp : AnalyticAt ℝ P (o β))
    (hj : P (o β) = J.toContinuousLinearMap)

theorem column (i : ι) :
    let d := Letter.Period.Magnetic.insertion R b hβ hb hp hj
    d.column 0 i (d.point 1) = R.map (β/2) β (o (β/2)) (J.symm (b i)) := by
  intro d
  have he : J.symm.toContinuousLinearMap.comp J.toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext fun y => J.symm_apply_apply y
  change R.map (1/2*β) (1*β) (o (1/2*β))
    (back J (Letter.Period.Magnetic.coordinate c hc hm β P (1/2) (o (1/2*β))) (b i)) = _
  rw [Letter.Period.Magnetic.coordinate,Function.comp_apply,one_mul,show 1/2*β = β/2 by ring,
    R.reference _ _ (half_pos hβ).le (half_le_self hβ.le) hb,hj,back,he,Ring.inverse_one]
  rfl

variable [Fintype ι] {F : ι → MvPowerSeries ι ℝ}
    {hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0}
    (q : ∀ M, Letter.Period.Magnetic.Direction.Evaluation (Letter.Period.Magnetic.insertion R b hβ hb hp hj) F M hz)
    {L : Ω → MvPowerSeries ι ℝ}

theorem tangent (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hL : ∀ M t, (q M).value 0 (fun x => x t) =
      Separated.project F M (QuotientRing.read F M (L t))) (t : Ω) (g : G) :
    PowerSeries.coeff 1 (Branch.line (fun i => (b.repr (J g) i : ℂ)) (complexSeries ι (L t))) =
      (R.map (β/2) β (o (β/2)) g t : ℂ) := by
  have h := (entry_readings R b hβ hb hp hj q (g := id) analyticAt_id hL).2 t
  rw [first h hz hd]
  let d := Letter.Period.Magnetic.insertion R b hβ hb hp hj
  let M := (Table.eval t).comp ((R.map (β/2) β (o (β/2))).comp J.symm.toContinuousLinearMap)
  have he : M (J g) = R.map (β/2) β (o (β/2)) g t := by
    simp only [M,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply,Table.eval_apply]
  conv_rhs => rw [← he,← b.sum_repr (J g),map_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Letter.Period.Magnetic.entry R b β J P id t [i] * _ = _
  rw [read_entry R b hβ hb hp hj analyticAt_id,map_smul,smul_eq_mul,
    Complex.ofReal_mul,mul_comm]
  change _ * ((d.read 0 (Table.eval t) [i] : ℝ) : ℂ) = _
  rw [Letter.Period.Magnetic.Direction.read,Letter.Period.Magnetic.Direction.read,
    Letter.Period.Magnetic.Direction.step,(Table.eval t).fderiv]
  rw [show d.column 0 i (d.point 1) = _ from column R b hβ hb hp hj i]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
