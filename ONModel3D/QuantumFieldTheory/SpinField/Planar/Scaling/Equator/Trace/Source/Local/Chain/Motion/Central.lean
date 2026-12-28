module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Motion.Weighted

/-! Interpolate the central rigid derivative bound on a cropped
table against the fourth moment of all external probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Mesh.Root (Trim)
open Mesh.Chain (observedTable Ordered)
open Response.Probe (MotionAt)

variable {I J : Type} [Fintype I] [Fintype J] {T : Grid.Table I} {U : Grid.Table J}
    {ν : Grid.Law} {h a B D : ℝ} {u : J ↪ I} {L n : ℕ}

theorem weighted_row (ht : Bounds ν h a B T) (hu : Trim T U u D)
    (ha : 0 < a) (hB : 1 ≤ B) (hl : 64 ≤ (L : ℝ)) (hr : 32 ≤ a * L) (hb : B ≤ L)
    (hm : (Fintype.card (J × Fin 2) : ℝ) ≤ L)
    (e : Fin n ↪ I × Fin 2) (c : ℝ) (f : (J × Fin 2 → ℝ) → ℝ)
    (hf : Cluster.Square (joint ν J).toMeasure
      (fun p => f (output U.signal p)) (Real.exp ((L : ℝ) ^ 2)))
    (hc : ∀ y, (∑ i, (y i) ^ 2) ≤ (L : ℝ) ^ 4 → |f y| ≤ Real.exp (-((L : ℝ) ^ 6))) :
    MeanAbs (joint ν I).toMeasure
      (fun p => f (output U.signal (Trim.restrict u p)) * mark T e c p)
      (motionPrice a B c n L) := by
  have hd := Chain.Report.mean_abs hl hm ha hr (zero_le_one.trans hB) hb
    (ht.trim hu).signal hf (fun p => hc (output U.signal p))
  have hp := Trim.preserving_restrict ν u
  have he := integral_map hp.aemeasurable
    (f := fun p => |f (output U.signal p)|) hf.measurable.abs.aestronglyMeasurable
  rw [hp.map_eq] at he
  have hh := weighted ht ha hB e c (hf.comap hp) (he.symm.trans_le hd.bound)
  have hq : price (Real.exp ((L : ℝ) ^ 2)) (markCost a B c n) (Real.exp (-((L : ℝ) ^ 2))) =
      motionPrice a B c n L := by
    rw [price, motionPrice, Real.sqrt_mul (Real.sqrt_nonneg _), ← mul_assoc, ← Real.exp_half,
      ← Real.exp_half, ← Real.exp_half, ← Real.exp_add]
    ring_nf
  rwa [hq] at hh

open Chain.Marked (Reads Prepared)
open Chain.Variation (Layout)

variable {S : Layout I} {P : Chain.Variation.Plan} {R N : ℝ}

theorem weighted_of_prepared (hs : Reads S P T) (hp : Prepared S P R N L 0)
    (ht : Bounds P.law h a B T) {i : I} (hu : Trim {T with root := i} U u D)
    (ha : 0 < a) (hB : 1 ≤ B) (hr : 32 ≤ a * L) (hb : B ≤ L)
    (hm : (Fintype.card (J × Fin 2) : ℝ) ≤ L) (hv : MotionAt L)
    (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    Weighted P.law T U u e c (motionPrice a B c n L) := by
  have hs' := (hs.reroot i).trim hu
  have hp' := hp.restrict u
  obtain ⟨h₁, h₂, h₃⟩ := hs'.mild hp'
  have hn := hs'.central hp' hm
  have hx := Real.exp_pos (-13 * (L : ℝ))
  have hy : 1 ≤ Real.exp (13 * (L : ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  have hw := weighted_row (ht.reroot i) hu ha hB hp.base.schedule.size hr hb hm e c
  let Z := hs'.acceleration
  refine ⟨fun p => Z.ordered P.law (output U.signal (Trim.restrict u p)), ?_, ?_⟩
  · intro j b d
    exact hw (fun y => (Z.ordered P.law y).totalPair j b d)
      ((Z.totalPair_square hx hy h₁ h₂ h₃ j b d).mono (hv.card hm))
      (fun y ht' => (hn y ht').1 j b d)
  intro j k hjk b d g
  exact hw (fun y => (Z.ordered P.law y).totalTriple j k b d g)
    ((Z.totalTriple_square hx hy h₁ h₂ h₃ j k b d g).mono (hv.card hm))
    (fun y ht' => (hn y ht').2 j k hjk b d g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
