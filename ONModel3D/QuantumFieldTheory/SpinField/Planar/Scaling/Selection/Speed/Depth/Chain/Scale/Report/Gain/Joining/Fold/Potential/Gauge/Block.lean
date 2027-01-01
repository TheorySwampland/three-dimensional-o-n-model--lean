module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent

/-! The sum of the individual limits recovers the full raw insertion. -/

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

theorem pieces (d s : ℕ) (H V : Layers A) :
    mixed hc hq s d H V = ∑ i : ↥(box m), sample hc hq d H i V s := by
  unfold mixed sample
  rw [← map_sum]
  refine congrArg _ (funext fun x => ?_)
  simp only [central,stem,Finset.sum_apply,sum_singleton]

theorem sum_layers (d : ℕ) (H V : Layers A) :
    increment hc hq d H V = ∑ i : ↥(box m), primitive hc hq d H i V := by
  have he : (fun s => mixed hc hq s d H V) = ∑ i : ↥(box m), sample hc hq d H i V := by
    funext s
    rw [Finset.sum_apply,pieces]
  rw [increment,he,map_sum]
  rfl

variable [Nonempty A]

include hz in
theorem unshifted (hν : IsFreeBoundaryState betaChi ν)
    (hs : Step ν hc q z (display hν).choose) (hh : Homogeneous z)
    (hk : 2 ≤ k) (hd : 0 < δ) (hD : 0 < D)
    (hf : Decays q (input d k) δ D H) (hv : Decays q (input d k) δ D V)
    (i : ↥(box m)) (ha : 0 < c) (hp : Decays z k c C (primitive hc hq d H i V)) :
    Tendsto (fun s : ℕ => evaluate hc hq z (2*s) d H
      (translate hs.homogeneous i.val (summed q V))) atTop
      (𝓝 (summed z (primitive hc hq d H i V))) := by
  have h₀ : (0 : Site) ∈ box 1 := Critical.mem_box_norm.mpr (by simp)
  simpa only [smul_zero,zero_add,Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply]
    using limit hc hq hz hν hs hh hk hd hD hf hv ⟨0,h₀⟩ i ha hp

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
