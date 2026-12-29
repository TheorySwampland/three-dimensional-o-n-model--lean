module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Move.Envelope

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Construction (ExteriorWallBound)
open Stress.Fixed.Gap.Report (Outside)
open Stress.Multiple.Expansion.Window (Table)
open Thermal.Exclusion.Delete.Exterior
open QFTInfra.Foundation
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {r : ℕ → ℕ} {X : ℕ → Observable} {C D M U B R : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Shell.Slots} {v : ℝ}

open Stress (ConformalLaw wardMoments_of_limit)
variable {μ : FieldLaw 2} {Δ : ℝ}

theorem Samples.initial (h : Samples ν S z a r X (move A Δ R 0) s M v)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun i => law ν S z (a i)) μ)
    (hm : ConformalLaw μ Δ) (hR : 0 < R) (hA : A.compact)
    (hs : ∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → R < radius x ∧ x 0 ≠ 0)
    (hC : 0 < C) (hc : Motion.WallCost C) (hr : Tendsto r atTop atTop)
    (ha : ∀ᶠ i in atTop, 16 * ((a i).val * ((256*r i:ℕ) : ℝ)) < R/2)
    (hU : 0 ≤ U) (hx : ∀ᶠ i in atTop, prediction (X i) (r i) ≤ U) :
    |v| ≤ Packing.density (C * M) s * (C^2 * U * Cube.l2 μ.toMeasure A.value) := by
  let P := move A Δ R 0
  have hp : P.compact := move_compact A Δ R hA hs 0
  have ht := Signal.norm_table hS hl P
  rw [show Cube.l2 μ.toMeasure P.value = _ from
    move_l2 A Δ R hA hs (wardMoments_of_limit hl) hm 0] at ht
  have ht' := ht.const_mul (C * (Packing.density (C * M) s * (C * U)))
  refine le_trans (h.bound hC hc hr hU hx ht' ?_) (le_of_eq (by ring))
  filter_upwards [ha, hr.eventually_ge_atTop 1] with i hi hri Y hY hy hprice
  have hcont := continuous_read (z := z) (a := a i) hS hp
  have habove := above (z := z) hS hp (fun j k _ hj => move_cap A Δ R hA hs hR j k hj) hi
  have hf := front hν hc hC (by omega : 2 ≤ 256 * r i)
    (Nat.lt_succ_self _) hY hy (IsBoundedObservable.of_continuous hcont) habove
  exact hf.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprice hC.le) (Real.sqrt_nonneg _))

theorem Samples.rough (h : Samples ν S z a r X A s M v)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hA : A.compact) (hs : ∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → R < radius x)
    (hC : 0 < C) (hc : Motion.WallCost C) (hD : 0 < D)
    (hd : ∀ᶠ n in atTop, ∃ q, ExteriorWallBound ν q 0 n D ∧ Outside q n)
    (hr : Tendsto r atTop atTop)
    (ha : ∀ᶠ i in atTop, 16 * ((a i).val * ((256*r i:ℕ) : ℝ)) < R)
    (hU : 0 ≤ U) (hx : ∀ᶠ i in atTop, prediction (X i) (r i) ≤ U)
    (hb : ∀ᶠ i in atTop, ∀ q, Outside q (256*r i) →
      ∫ σ, |read S z (a i) A σ| ∂q.toMeasure ≤ B) :
    |v| ≤ Packing.density (C * M) s * (D * C * U * B) := by
  have ht : Tendsto (fun i => 256*r i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (r i) (by decide : 0 < 256)) hr
  refine h.bound hC hc hr hU hx tendsto_const_nhds ?_
  filter_upwards [ha, ht.eventually_gt_atTop 0, ht.eventually hd, hb]
    with i hi hri hw hbi Y hY hy hprice
  obtain ⟨q, hq, hqo⟩ := hw
  have hcont := continuous_read (z := z) (a := a i) hS hA
  have hh := hq.estimate hν hri hY hy (IsBoundedObservable.of_continuous hcont)
    (outside hS hA hs hi)
  have hz (σ : Ω) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext y
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  simp only [hz] at hh
  have hd' := mul_le_mul_of_nonneg_left hprice hD.le
  refine hh.trans ((mul_le_mul hd' (hbi q hqo) (integral_nonneg fun _ => abs_nonneg _)
    ((mul_nonneg hD.le (Motion.prediction_nonneg hY _)).trans hd')).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
end
