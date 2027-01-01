module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Panel

/-! Linearity in the distinguished cell and the linear part of
the field transport at degree zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hh : Homogeneous q} {m s n a N k d : ℕ} {δ D b M : ℝ}
    {H V : Layers A}
open Actual.Update
open Actual.Update.Ring
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Reading.Orbit.Insertion (Degree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Filter NonGaussian
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η ρ c C : ℝ}
variable [Nonempty A] {z : Letters A} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {hz : ∀ S x, 0 < entries z S x}
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Transport (summed_hasSum)
open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub zeroMean_sum)
open scoped Topology

omit [Nonempty A] in
theorem mixed_sub (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H V W : Layers A) :
    Potential.increment hc hq d H (V-W) =
      Potential.increment hc hq d H V - Potential.increment hc hq d H W := by
  rw [Potential.increment,Potential.increment,Potential.increment,← map_sub]
  apply congrArg
  funext s
  change vary hc hq s d (fun _ => H) (Power.centralMap A m s (V-W)) =
    vary hc hq s d (fun _ => H) (Power.centralMap A m s V) -
      vary hc hq s d (fun _ => H) (Power.centralMap A m s W)
  rw [map_sub,map_sub]

omit [Nonempty A] in
theorem summed_difference (hd : 0 < δ) (hV : Decays q 2 δ D V) (hH : Decays q 2 δ D H) :
    summed q (V-H) = summed q V - summed q H := by
  refine HasSum.tsum_eq (f := fun r => (Hilbert.tests q).expand (box r) ((V-H) r)) ?_
  refine ((summed_hasSum (k := 1) hd le_rfl hV).sub
    (summed_hasSum (k := 1) hd le_rfl hH)).congr_fun fun r => ?_
  simp only [Pi.sub_apply,← Meet.Correction.expand_apply,map_sub]

theorem leading (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) (hh : Homogeneous q) (ht : K.push q = z)
    (hd : 0 < δ) (hH : Decays q 2 δ D H)
    (he : 0 < c) (hf : Decays z 2 c C (Potential.increment hc hq 0 H H)) :
    summed z (Potential.increment hc hq 0 H H) = advance hh hq ht (summed q H) := by
  have h := (summed_hasSum (k := 1) hd le_rfl hH).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h' : Tendsto (fun N => (Hilbert.tests q).expand (box N) (partialWord H N))
      atTop (𝓝 (summed q H)) := h.congr fun n => (partial_expand q H n).symm
  refine tendsto_nhds_unique (Potential.Cell.tendsto he hf)
    ((Potential.Cell.localized hz ((advance hh hq ht).continuous.continuousAt.tendsto.comp h')).congr
      fun N => ?_)
  have hf₀ : (Hilbert.tests q).expand (box (combine N m)) (central m N H) =
      blockSum hh m ((Hilbert.tests q).expand (box N) (partialWord H N)) := by
    have hg : central m N H =
        ∑ u : ↥(box m), partialWord H N ∘ Balance.crop (move_inside u.property (child_room m N)) := by
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [hg,← Meet.Correction.expand_apply,map_sum,blockSum_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [Meet.Correction.expand_apply,expand_crop hh]
  symm
  change (Hilbert.tests z).expand (box N) (Potential.mixed hc hq N 0 H H) =
    (Hilbert.sample z hz).localize (box N)
      (advance hh hq ht ((Hilbert.tests q).expand (box N) (partialWord H N)))
  rw [Meet.Reading.Sample.localize_apply,Meet.Reading.Sample.projection,advance_apply,← hf₀]
  refine congrArg _ (funext fun y => ?_)
  rw [Potential.mixed,vary,Meet.Coefficient.backward_apply,Meet.Taylor.zero]
  exact Meet.Taylor.actual_report (Hilbert.sample q hq) ht (Meet.Terminal.support hc N) y _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
