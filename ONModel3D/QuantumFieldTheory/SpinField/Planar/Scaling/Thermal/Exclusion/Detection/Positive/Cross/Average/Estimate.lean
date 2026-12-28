module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Distance

/-! The change in a bounded invariant reading is controlled by a
single distance on the reflection plane, uniformly over the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Wall (Pair Observable vacuum)
open Wall.Separation (fieldMeasure)
open Wall.Separation.Distance (Ball)
open Mixing (average averaged turn Portion below_plane)
open Selection.Threshold (Fiber)
open Axial (far shifted)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {K : Family N Axial.width}
  {d : ℝ} {m j : ℕ} {i : ι} {U : Pair} {F : Observable}

theorem local_le (hh : 1 ≤ size (Axial.width j) (N i))
    (hr : radius (Axial.width j) (N i) ≤ 2^m * N i) (h : Ball (2^m * N i) F) :
    ‖localVector K d m j i F‖ ≤ ‖signal d K m (j,i)‖ := by
  have hs : DependsOn (sample K j i) (box (2^m*N i) : Set Site) :=
    (read_depends hh _).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hr))
  have hw : Portion (sample K j i) (2^m * N i) (F * sample K j i) :=
    ⟨fun _ _ e => congrArg₂ (· * ·) (h.2.1 e) (hs e),
      fun σ => mul_nonneg (h.2.2 σ).1 (sample_nonneg _ _ _ _),
      fun σ => mul_le_of_le_one_left (sample_nonneg _ _ _ _) (h.2.2 σ).2⟩
  rw [localVector,signal,norm_smul,norm_smul]
  refine mul_le_mul_of_nonneg_left (Lp.norm_le_norm_of_ae_le ?_) (norm_nonneg _)
  filter_upwards [hw.plane_nonneg (2^m * N i),hw.plane_le (2^m * N i)] with σ ha hb
  exact (Real.norm_of_nonneg ha).trans_le (hb.trans (le_abs_self _))

theorem difference (hh : 1 ≤ size (Axial.width j) (N i))
    (hr : radius (Axial.width j) (N i) ≤ 2^m * N i) (h : Ball (2^m * N i) F)
    (hF : ∀ σ, F (turn σ) = F σ)
    (hx : ∀ σ, U.X σ = Axial.width j ^ (-d) * sample K j i σ)
    (hy : ∀ σ, U.Y σ = far m ^ (2*d) * shifted N K d (far m) j i σ) :
    |(∫ σ, F σ ∂(fieldMeasure (averaged U)).toMeasure) -
      ∫ σ, F σ ∂(fieldMeasure U).toMeasure| ≤
        ‖signal d K m (j,i)‖ * dist (projected d K m (j,i)) (signal d K m (j,i)) := by
  have hp : 1 ≤ 2^m * N i := by unfold radius at hr; omega
  have hv := below_plane h.2.1 le_rfl
  obtain ⟨ha,hb⟩ := insert (K := K) (d := d) hh hp hv hF hx hy
  rw [ha,hb,← inner_sub_right,dist_eq_norm]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (local_le hh hr h) (norm_nonneg _))

variable {P : Fiber} {C : ℕ → Frame P l} {χ : P.Charge} {s ε : ℝ}
  {Y : ℕ × ι → Pair}

theorem uniform (hn : Tendsto N l atTop) (hk : Grounded C χ K)
    (hi : Fixed (C m) χ) (hr : Readout l N (P.bottom χ) K m Y)
    (hs : 0 < s) (hy : 2*s < far m) (hε : 0 < ε) :
    ∀ᶠ z : ℕ × ι in atTop.curry l, ∀ F : Observable, Ball ⌊s*N z.2⌋₊ F →
      (∀ σ, F (turn σ) = F σ) →
      |(∫ σ, F σ ∂(fieldMeasure (averaged (Y z))).toMeasure) -
        ∫ σ, F σ ∂(fieldMeasure (Y z)).toMeasure| < ε := by
  have ht := (hk.norm m).mul (near hk hi)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hε,hr,geometry hn hs hy] with z hz hread hg F hf hF
  obtain ⟨hh,hl,hu⟩ := hg
  have hv : Ball (2^m * N z.2) F :=
    ⟨hf.1,hf.2.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hu.le)),hf.2.2⟩
  exact (difference (K := K) (m := m) (d := P.bottom χ) hh (by omega)
    hv hF hread.1 hread.2).trans_lt hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
