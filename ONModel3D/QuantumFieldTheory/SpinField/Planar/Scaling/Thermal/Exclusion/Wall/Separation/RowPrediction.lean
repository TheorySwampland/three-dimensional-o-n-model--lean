module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.MagneticBin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ZeroProjection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Table
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ApproxField

/-! Apply the physical one-sided prediction estimate to an arbitrary
moving score on the remote table. The predicted score is approximated
on the full local angular region by a fixed finite magnetic row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Block (Generates)
open Recovery.Cell (Row read mean)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D H : ι → Set Site} {W X : ι → Reading}
  {b : ℕ → Recovery.Cut} {V : Set (Point 2)}

open Block.Distance (One)
open Recovery.Cell (information)

variable {A B : ℕ → Set Site}

theorem predicted_row (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop)
    (ho : One A B ν S (probeUnit ν S p) (Window.mesh h) b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ i in l, ∀ T, Valid T → DependsOn T (B (j i)) →
      ∃ w : Row n → ℝ, (∀ r, w r ∈ Set.Icc (0:ℝ) 1) ∧
      loss vacuum (predictOld (A (j i)) T)
        (fun σ => w (read b n (Window.normalized h (j i) σ))) ≤ ε := by
  have hu : ν.toMeasure = vacuum := congrArg ProbabilityMeasure.toMeasure
    (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)
  filter_upwards [ho _ (sq_pos_of_pos hε)] with n hn
  filter_upwards [hj.eventually hn] with i hi T ht hd
  let G := Window.normalized h (j i)
  let w := mean ν b n G T
  have hg : Measurable G := ((lattice_scaled hS (probeUnit ν S p)) _).1
  have hw : Valid (fun σ => w (read b n (G σ))) :=
    ⟨Cell.measurable_row b n hg w,fun _ => Cell.mean_mem ν b n G ht.2 _⟩
  have hp := predictOld_valid (A (j i)) ht
  refine ⟨w,Cell.mean_mem ν b n G ht.2,Block.Variation.quadratic
    ((hp.int vacuum).sub (hw.int vacuum)) (.of_forall fun σ =>
      ((hp.gap hw).2 σ).2) hε ?_⟩
  have hv : (∫ σ, ((ν.toMeasure[T | information (A (j i))]) σ -
      w (read b n (G σ)))^2 ∂ν.toMeasure) < ε^2 := hi T ht.1 ht.2 hd
  rw [hu,Cell.information_eq] at hv
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hv
  filter_upwards [predictOld_eq (A (j i)) ht] with σ hσ
  exact congrArg (fun a => (a - w (read b n (G σ)))^2) hσ.symm

theorem WeakZero.remote (hw : WeakZero h l j W)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hd : ∀ᶠ i in l, DependsOn (W i) (A (j i)))
    (hb' : Generates V Q b)
    (ho : One A B ν S (probeUnit ν S p) (Window.mesh h) b)
    (hx : ∀ᶠ i in l, Valid (X i) ∧ DependsOn (X i) (B (j i))) :
    Tendsto (fun i => ∫ σ, W i σ * X i σ ∂vacuum) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := (predicted_row h hν hS hj ho (half_pos hε)).exists
  have ht := hw.bin hS hm hb (magnetic_bin h hν hS hj hb' n) (half_pos hε)
  filter_upwards [hd,hx,ht,hn] with i hi hX hv he
  obtain ⟨w,hw',he'⟩ := he _ hX.1 hX.2
  let e := Fintype.equivFin (Row n)
  have ha := hv (fun k => w (e.symm k)) (fun k =>
    (abs_of_nonneg (hw' _).1).trans_le (hw' _).2)
  dsimp only [e] at ha
  simp only [Equiv.symm_apply_apply] at ha
  have hg : Measurable (Window.normalized h (j i)) :=
    ((lattice_scaled hS (probeUnit ν S p)) _).1
  have ht' : Stress.Fixed.Gap.Report.Test (W i) 1 := ⟨hm i,hb i⟩
  have hv' : Valid (fun σ => w (read b n (Window.normalized h (j i) σ))) :=
    ⟨Cell.measurable_row b n hg w,fun _ => hw' _⟩
  have hu := score_loss ((predictOld_valid (A (j i)) hX.1).int vacuum)
    (hv'.int vacuum) (hm i) (fun σ =>
      (Real.norm_eq_abs _).trans_le (hb i σ))
  rw [one_mul] at hu
  rw [Real.dist_eq,sub_zero]
  simp_rw [mul_comm (W i _)] at hu ha ⊢
  rw [projected_integral (hX.1.int vacuum) (hm i) hi
    (((show Stress.Fixed.Gap.Report.Test (X i) 1 from ⟨hX.1.1,hX.1.abs⟩).mul ht').integrable _)]
  have hs (a b : ℝ) : |a| ≤ |a-b| + |b| := by
    simpa only [sub_zero] using abs_sub_le a b 0
  exact (hs _ _).trans_lt ((add_lt_add_of_le_of_lt (hu.trans he') ha).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
