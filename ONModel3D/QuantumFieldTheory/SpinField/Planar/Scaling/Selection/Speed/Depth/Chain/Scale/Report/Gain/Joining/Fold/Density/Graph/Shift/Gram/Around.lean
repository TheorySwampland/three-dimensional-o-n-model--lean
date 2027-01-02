module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Affine
import Mathlib.Tactic.Linarith

/-! All fixed offsets of a logarithmically moving center see the same limiting table, with both signs and every retained period tested together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram

open Filter Finset Network Meet Selection.Path Selection.Path.Series PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open Reconcile.Projection (rawGram raw_entry word_analytic gram_unit sample_origin)
open Meet.Resolvent (Sequence)
open Meet.Graph (Entries)
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {B : ℝ}

def around (l : Filter ℕ) (w : ℕ → ℝ) (B : ℝ) : Filter (ℕ × ℤ) :=
  Filter.comap Prod.fst l ⊓ Filter.principal {z | |(z.2:ℝ)| ≤ B * window w z.1}

theorem around_iff {P : ℕ × ℤ → Prop} :
    (∀ᶠ z in around l w B, P z) ↔ ∀ᶠ s in l, ∀ a : ℤ, |(a:ℝ)| ≤ B * window w s → P (s,a) := by
  rw [around,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono fun s hs a ha => hs (s,a) rfl ha
  intro h
  filter_upwards [h] with s hs z hz
  subst s
  exact hs z.2

theorem moving (hw : PositiveScale l w) (hJ : Depth.Common l w J) (B : ℝ) (t : ℤ) :
    Tendsto (fun z : ℕ × ℤ => move (t+z.2) z.1) (around l w B) l := by
  obtain ⟨m,hm⟩ := exists_nat_ge (|(t:ℝ)|+B)
  intro U hU
  apply around_iff.mpr
  filter_upwards [Lag.Ordinary.previous hw hJ (show ∀ᶠ n in l, n ∈ U from hU),
    (Contact.room hw hJ.nonneg hJ.room).graphs m,hw.large] with s hs hr hu a ha
  refine hs (t+a) (le_trans ?_ hr)
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_add]
  have ht := mul_le_mul_of_nonneg_right hm (zero_le_one.trans hu)
  exact (abs_add_le ..).trans (by linarith only [ha,ht,le_mul_of_one_le_right (abs_nonneg (t:ℝ)) hu])

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V) (u : Wide)

include H in
theorem gram_limit (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width))) (B : ℝ) :
    Tendsto (fun z : ℕ × ℤ => rawGram F (Read.atTime o u R p z.1 0 0 z.2))
      (around l w B) (𝓝 (rawGram F V)) := by
  have hs (a : Flow.Family) :
      Tendsto (fun z : ℕ × ℤ => Read.atTime o u R p z.1 0 0 z.2 a)
        (around l w B) (𝓝 (V a)) := by
    let t := Flow.period F.ratio.val F.period a
    have h := ((word_analytic o u a _).continuousAt.tendsto.comp (ho.comp (moving hw hJ B t)))
    rw [F.put_slice,H.steady u] at h
    simpa only [Read.atTime,sample_origin,Function.comp_def,t] using h
  refine Flow.Cut.tendsto_matrix fun i j => ?_
  simp only [raw_entry,bridgeMatrix,Matrix.of_apply]
  exact tendsto_finsetSum _ fun q _ => tendsto_const_nhds.smul (hs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
