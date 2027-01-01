module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Bucket

/-! Apply the same doubled panel to the raw insertion and to its constant and translated primitives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


namespace Gauge
set_option maxHeartbeats 1100000

open Actual.Update
open Actual.Ancestor.Marginal.Trim (stem stem_cut bud_read)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Layer.Band.Tree (grouped)
local notation "τ" => StatisticalMechanics.move
variable {A U : Type} {m N s d k : ℕ} {u : Site} {P : Precision}
    {δ D c C ρ : ℝ} {ν : ProbabilityMeasure Ω}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) {H V : Layers A}


open scoped Topology

theorem panel_one (hh : Homogeneous q) (m : ℕ) :
    blockSum hh m (Hilbert.tests q).one =
      ((box m).card:ℝ) • (Hilbert.tests q).one := by
  simp only [blockSum_apply,Meet.Restart.Layer.translate_one,sum_const,card_univ,
    Fintype.card_coe,Nat.cast_smul_eq_nsmul]

variable [Nonempty A]
include hz in
theorem balance (hν : IsFreeBoundaryState betaChi ν)
    (hs : Step ν hc q z (display hν).choose) (hh : Homogeneous z)
    (hk : 1 ≤ k) (hd : 0 < δ) (hD : 0 < D)
    (hf : Decays q (input d (2*k)) δ D H) (hv : Decays q (input d (2*k)) δ D V)
    (ha : 0 < c)
    (hp : ∀ {V}, Decays q (input d (2*k)) δ D V →
      ∀ i, Decays z (2*k) c C (primitive hc hq d H i V))
    {a b : ℝ}
    {B : ↥(box 1) → Layers A} (hB : ∀ v, Decays q (input d (2*k)) δ D (B v))
    (he : summed q V = a • (Hilbert.tests q).one +
      b • ∑ v, (translate hs.homogeneous v.val (summed q (B v))-summed q (B v))) :
    summed z (increment hc hq d H V) =
      (a * (box m).card * (if d = 0 then (1:ℝ) else 0)) • (Hilbert.tests z).one +
      b • ∑ v, gradient hh v (fun i => summed z (primitive hc hq d H i (B v))) := by
  have ht : Tendsto (fun s : ℕ => evaluate hc hq z (2*s) d H
      (blockSum hs.homogeneous m (summed q V))) atTop
      (𝓝 (summed z (increment hc hq d H V))) := by
    rw [sum_layers,summed_sum (fun i _ => hp hv i) ha hk]
    simp only [blockSum_apply,map_sum]
    exact tendsto_finsetSum _ fun i _ =>
      unshifted hc hq hz hν hs hh (by omega) hd hD hf hv i ha (hp hv i)
  have hx (s : ℕ) : evaluate hc hq z (2*s) d H
      (blockSum hs.homogeneous m (summed q V)) =
      (a * (box m).card * (if d = 0 then (1:ℝ) else 0)) • (Hilbert.tests z).one +
      b • ∑ v : ↥(box 1), evaluate hc hq z (2*s) d H (blockSum hs.homogeneous m
        (translate hs.homogeneous v.val (summed q (B v)) - summed q (B v))) := by
    simp only [he,map_add,map_smul,panel_one,evaluate_one,smul_smul,map_sum,mul_assoc]
  have hu := tendsto_finsetSum univ fun v _ =>
    passing hc hq hz hν hs hh (by omega) hd hD hf (hB v) v ha (hp (hB v))
  refine tendsto_nhds_unique ht ?_
  simp_rw [hx]
  exact tendsto_const_nhds.add (hu.const_smul b)

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
