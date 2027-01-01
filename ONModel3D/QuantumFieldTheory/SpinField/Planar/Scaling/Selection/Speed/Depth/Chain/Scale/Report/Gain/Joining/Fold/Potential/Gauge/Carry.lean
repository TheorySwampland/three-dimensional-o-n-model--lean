module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Sum

/-! Reindex the fine positions by their displacement. Crossing a face of the cell contributes one coarse translation. -/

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


open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Meet.Restart.Layer (turn)
open scoped Topology

def carry (v : ↥(box 1)) (i : ↥(box m)) : ↥(box 1) :=
  ⟨index 0 m (i.val+v.val),Couple.carry_mem i v⟩

omit [Fintype A] [MeasurableSingletonClass A] in
theorem permutation (p : Homogeneous q) (v : ↥(box 1)) (m : ℕ) (X : Hilbert q) :
    blockSum p m (translate p v.val X-X) =
      ∑ i : ↥(box m), (translate p (width m • (carry v i).val+(turn m v.val i).val) X -
        translate p (turn m v.val i).val X) := by
  have he (i : ↥(box m)) :
      width m • (carry v i).val+(turn m v.val i).val = i.val+v.val := add_sub_cancel _ _
  rw [map_sub,blockSum_apply,blockSum_apply,sum_sub_distrib]
  simp only [he,translate_apply_add]
  exact congrArg (_ - ·) (Equiv.sum_comp (turn m v.val) fun i => translate p i.val X).symm

def gradient (h : Homogeneous z) (v : ↥(box 1)) (G : ↥(box m) → Hilbert z) :=
  ∑ i : ↥(box m), (translate h (carry v i).val (G (turn m v.val i)) - G (turn m v.val i))

variable [Nonempty A]

include hz in
theorem passing (hν : IsFreeBoundaryState betaChi ν)
    (hs : Step ν hc q z (display hν).choose) (hh : Homogeneous z)
    (hk : 2 ≤ k) (hd : 0 < δ) (hD : 0 < D)
    (hf : Decays q (input d k) δ D H) (hv : Decays q (input d k) δ D V)
    (v : ↥(box 1)) (ha : 0 < c)
    (hp : ∀ i, Decays z k c C (primitive hc hq d H i V)) :
    Tendsto (fun s : ℕ => evaluate hc hq z (2*s) d H
      (blockSum hs.homogeneous m (translate hs.homogeneous v.val (summed q V) - summed q V))) atTop
      (𝓝 (gradient hh v fun i => summed z (primitive hc hq d H i V))) := by
  simp only [permutation,map_sum,gradient]
  simp only [map_sub]
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (limit hc hq hz hν hs hh hk hd hD hf hv (carry v i) _ ha (hp _)).sub
    (unshifted hc hq hz hν hs hh hk hd hD hf hv _ ha (hp _))

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
