module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Gradient

/-! A gradient is a sum of true one-site differences. The retained
spatial and radial cutoffs contain every term touching the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Filter MeasureTheory NonGaussian Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Real (exp)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {k m n : ℕ} {d D : ℝ}
    {f : ∀ r, Word A r → ℝ}

def gradient (h : Homogeneous p) (f : ∀ r, Word A r → ℝ) (i : Site) :=
  ∑' r : ℕ, ∑' u : Site, Layer.difference p i (atom h f r u)

def Potential (h : Homogeneous p) (f : ∀ r, Word A r → ℝ) : Prop :=
  ∀ i, Tendsto (fun N => Layer.difference p i (whole p N)) atTop (𝓝 (gradient h f i))

theorem touch_difference (h : Homogeneous p) (f : ∀ r, Word A r → ℝ)
    {i : Site} (hi : i ∈ box m) (r : ℕ) :
    Layer.difference p i (touch h f m r) = ∑' u : Site, Layer.difference p i (atom h f r u) := by
  rw [touch,packet,map_sum]
  exact (tsum_eq_sum fun u hu => atom_difference h f hi hu).symm

theorem touch_gradient (h : Homogeneous p) (hd : 0 < d) (hk : 2 ≤ k)
    (hf : Decays p k d D f) {i : Site} (hi : i ∈ box m) :
    Layer.difference p i (∑' r, touch h f m r) = gradient h f i := by
  rw [ContinuousLinearMap.map_tsum _ (touch_summable h hd hk hf m)]
  exact tsum_congr fun r => touch_difference h f hi r

theorem Potential.supplies (h : Homogeneous p) (hd : 0 < d) (hk : 2 ≤ k)
    (hf : Decays p k d D f) (hpot : Potential h f) (hm : 3*m ≤ 2*n) :
    ∀ i ∈ box m, Carrier.supplies p i
      ((Hilbert.tests p).expand (box n) (energy f n) + reserve h f m n) := by
  intro i hi
  have he : Layer.difference p i
      ((Hilbert.tests p).expand (box n) (energy f n) + reserve h f m n) = gradient h f i := by
    rw [← touch_gradient h hd hk hf hi,← (touch_summable h hd hk hf m).sum_add_tsum_nat_add
      (n/16+1),expand_energy h f n,map_add,map_add]
    refine congrArg (· + Layer.difference p i (reserve h f m n)) ?_
    rw [map_sum,map_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [map_sum,touch,packet,map_sum]
    have hs := energy_cover hm (Nat.lt_succ_iff.mp (mem_range.mp hr))
    exact (sum_subset hs fun u _ hu => atom_difference h f hi hu).symm
  unfold Carrier.supplies
  rw [he]
  exact hpot i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
