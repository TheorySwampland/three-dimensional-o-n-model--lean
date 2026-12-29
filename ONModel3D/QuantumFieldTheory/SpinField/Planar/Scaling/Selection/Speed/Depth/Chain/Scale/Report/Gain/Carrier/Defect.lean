module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Mask.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Mask.Total
import Mathlib.Tactic.Ring

/-! Remove the independent center from the annular experiment.
The resulting defect compares two finite marginals of a single
physical report law. No positivity constants occur in this step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory NonGaussian Reference
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Word Sensor)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L m n N : ℕ} {p : Letters A} {ν : ProbabilityMeasure Ω}

private theorem split_noise (a b c : ℝ) {d : ℝ} (hd : 0 < d) :
    a*d*(b*d)/(c*d) = b*(a/c)*d := by
  rw [show a*d*(b*d)=a*b*d*d by ring,mul_div_mul_right _ _ hd.ne']
  ring

private theorem splice_atom [Nonempty A] (P : Sensor A c L) (b : Law A)
    (ha : ∀ j (v : Word A j), P.mass ν v = entries p (box j) v)
    (hm : m ≤ n) (hn : n ≤ N) (y : Word A n) (x : Word A m) (z : ↥(outer n N) → A) :
    (separate (sample P b m n N ν) (fun w => w.2.1) (fun w => w.2.2) Prod.fst).real {(y,x,z)} =
      splice p (Critical.Cut.box_subset hn) (box m) (glue n N (glue m n x (extra m y)) z) *
        ∏ i : ↥(box m), b.mass (extract hm y i) := by
  have hd := Finset.prod_pos (s := Finset.univ) (fun i _ => b.positive (extract hm y i))
  rw [separate_atom _ measurable_snd.fst measurable_snd.snd measurable_fst,
    mask_inner P b ν ha hm hn,mask_outer P b ν ha hm hn y x,mask_ring P b ν ha hm hn,
    split_noise _ _ _ hd]
  let u := glue m n x (extra m y)
  let w := glue n N u z
  change _ = (entries p (outer m N) (extra m w) *
    (entries p (box n) (extract hn w) / entries p (outer m n) (extra m (extract hn w)))) * _
  rw [show extract hn w = u from extract_glue hn u z,show extra m u = extra m y from
    extra_glue x (extra m y)]

theorem mask_discrepancy [Nonempty A] (P : Sensor A c L) (b : Law A)
    (ha : ∀ j (v : Word A j), P.mass ν v = entries p (box j) v)
    (hm : m ≤ n) (hn : n ≤ N) :
    discrepancy p (Critical.Cut.box_subset hn) (box m) ≤
      2 * Stress.Fixed.Gap.Report.error (sample P b m n N ν)
        (fun w => w.2.1) (fun w => w.2.2) Prod.fst := by
  refine le_trans (le_of_eq ?_) (variation (sample P b m n N ν)
    measurable_snd.fst measurable_snd.snd measurable_fst)
  rw [discrepancy,← mask_total b hm hn]
  refine Finset.sum_congr rfl ?_
  rintro ⟨y,x,z⟩ _
  have hd := Finset.prod_pos (s := Finset.univ) (fun i _ => b.positive (extract hm y i))
  rw [splice_atom P b ha hm hn,observed,show (fun w : Word A n × Word A m ×
    (↥(outer n N) → A) => (w.1,w.2.1,w.2.2)) = id from rfl,Measure.map_id,
    mask_atom P b ν hm hn,ha,← sub_mul,abs_mul,abs_of_pos hd]

theorem physical_discrepancy (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} {o : Site} {L m n N : ℕ} (P : Sensor A o L)
      (_ : ∀ j (v : Word A j), P.mass ν v = entries p (box j) v) (_ : m ≤ n) (hn : n ≤ N),
      P.Small n (domain n) δ →
      discrepancy p (Critical.Cut.box_subset hn) (box m) ≤
        C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := annular hν ht
  refine ⟨δ,2*C,c,hδ,mul_pos zero_lt_two hC,hc,?_⟩
  intro A _ _ _ p o L m n N P ha hm hn hs
  let b := P.read (Stress.Fixed.exterior 0) 0
  let _ : Nonempty A := b.nonempty
  have he := h (mask_model_one P b m n N ν) measurable_snd.fst measurable_snd.snd
    measurable_fst (mask_small (m := m) (b := b) hs)
  refine ((mask_discrepancy P b ha hm hn).trans
    (mul_le_mul_of_nonneg_left he zero_le_two)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
