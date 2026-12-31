module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Width

/-! Multiplying each formal coordinate by its long chain price commutes with taking its constant term and passing to every stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Letter.Period
open Magnetic.Germ (specialize sample sample_mul sample_const)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Filter
open scoped Topology Matrix

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V} {t : Gain F o} (d : Reading t s.response)
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {X : Family → MvPowerSeries (Fin r) ℝ}
    {η β : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone} {M : ℕ}

def raised (t : Gain F o) (X : Family → MvPowerSeries (Fin r) ℝ) (w : Family) :=
  t.a ^ total w • X w

omit [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem scaled_raised (t : Gain F o) (X : Family → MvPowerSeries (Fin r) ℝ) (v : ℝ) (i : F.Tone) :
    scaled F (t.raised X) v i = t.a ^ total i.val.val • scaled F X v i := by
  rw [scaled,raised,mul_smul_comm,scaled]

omit [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem constant_raised (t : Gain F o)
    (hX : ∀ (v : Wide) i, constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (v : Wide) (i : F.Tone) :
    constantCoeff (scaled F (t.raised X) v.val i) = F.slice t.sheet v.width i := by
  rw [scaled_raised,Algebra.smul_def,map_mul,← c_eq_algebraMap,constantCoeff_C,hX,← t.down_slice,down_apply,inv_pow]
  exact mul_inv_cancel_left₀ (pow_ne_zero _ (zero_lt_one.trans_le t.one).ne') _

theorem sample_scalar (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (a : ℝ) {f : (Fin r → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    sample Z M (fun z => a * f z) = a • sample Z M f := by
  rw [sample_mul Z M analyticAt_const hf,sample_const,smul_mul_assoc]
  exact congrArg (a • ·) (one_mul (sample Z M f))

omit [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem down_sample (t : Gain F o) (hx : AnalyticAt ℝ x 0)
    (ht : ∀ i, sample Z M (fun z => x z i) = reduce Z M (scaled F (t.raised X) η.val i))
    (i : F.Tone) :
    sample Z M (fun z => t.down (x z) i) = reduce Z M (scaled F X η.val i) := by
  simp only [down_apply]
  have hh : AnalyticAt ℝ (fun z => x z i) 0 := ((Table.eval i).analyticAt _).comp hx
  rw [sample_scalar Z M _ hh,ht,scaled_raised,map_smul,smul_smul,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (zero_lt_one.trans_le t.one).ne'),one_smul]

theorem Reading.flow_analytic (h : η.val < β.val) :
    AnalyticAt ℝ (d.flow η.val β.val) (F.slice t.sheet η.width) := by
  have hp : AnalyticAt ℝ (F.put t.sheet η.width) (F.slice t.sheet η.width) :=
    analyticAt_const.add (((F.inject η.width).analyticAt _).comp
      (analyticAt_id.sub analyticAt_const))
  have he := d.symbol.analytic.comp_of_eq hp (F.put_slice _ _)
  rw [show d.flow η.val β.val = _ from funext (d.flow_eq η h)]
  exact ((F.emit r η h).analyticAt _).comp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
