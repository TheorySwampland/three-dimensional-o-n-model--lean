module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Small

/-! Pass the shifted response to the infinite Hilbert vector for one input position. -/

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

theorem telescope (hk : 2 ≤ k) (hd : 0 < δ) {f : Layers A}
    (h : Decays z k δ D (Actual.Update.Field.increment f)) :
    Tendsto (fun s : ℕ => (Hilbert.tests z).expand (box s) (f s)) atTop
      (𝓝 (summed z (Actual.Update.Field.increment f))) := by
  have ht := Transport.summed_hasSum (k := 1) hd le_rfl (h.mono (by omega) le_rfl le_rfl)
  simpa only [Function.comp_def,Actual.Update.Field.increment_sum] using
    ht.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

variable [Nonempty A]

include hz in
theorem limit (hν : IsFreeBoundaryState betaChi ν)
    (hs : Step ν hc q z (display hν).choose) (hh : Homogeneous z)
    (hk : 2 ≤ k) (hd : 0 < δ) (hD : 0 < D)
    (hf : Decays q (input d k) δ D H) (hv : Decays q (input d k) δ D V)
    (u : ↥(box 1)) (i : ↥(box m)) (ha : 0 < c)
    (hp : Decays z k c C (primitive hc hq d H i V)) :
    Tendsto (fun s : ℕ => evaluate hc hq z (2*s) d H
      (translate hs.homogeneous (width m • u.val+i.val) (summed q V))) atTop
      (𝓝 (translate hh u.val (summed z (primitive hc hq d H i V)))) := by
  obtain ⟨ρ,hρ,hr⟩ := physical hν m d k (by omega) hd D
  have ht := (translate hh u.val).continuous.continuousAt.tendsto.comp
    (telescope hk ha (f := sample hc hq d H i V) hp)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h₁ := ((vanish m d hD hd hD.le).add he).add (tendsto_iff_norm_sub_tendsto_zero.mp ht)
  rw [zero_add,zero_add] at h₁
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h₁
  filter_upwards [hr,eventually_ge_atTop 1] with s h hs'
  have ht' := (h hc hq hz hs hf hv i).2 u (move_inside u.property (by omega : 1+s ≤ 2*s))
  have hm := estimate hc hq hz hs.homogeneous hs.push hk hd hD hf hv hh u i _ ht'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hm le_rfl)

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
