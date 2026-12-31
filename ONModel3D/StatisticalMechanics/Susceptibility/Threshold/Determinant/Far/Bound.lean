module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Window
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Detector
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Sample

/-! Uniform first differences for the far dipole. The factor in the
difference estimate can be reduced from the outer mesh to the initial
radius without changing the constant. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far

open Filter MeasureTheory Synchronous Projection
open QuantumFieldTheory.SpinField Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open Thermal.Infrared.Correlation (windows)
open scoped ENNReal

variable {ν : State} {S : LatticeFamily} {f : RealTest} {N J : ℕ → ℕ}
    {F : ℕ → Frame} {U : ℕ → Reading} {d : ℝ}

private theorem norm_eq (ν : State) (V : Reading) :
    ‖Line.read ν V‖ = Smooth.cost ν.toMeasure (by decide : 0 < 2) V := by
  change ‖vec ν V‖ = lpNorm V ((2:ℕ):ℝ≥0∞) ν.toMeasure
  rw [Lp.norm_def,eLpNorm_congr_ae (vec_ae ν V),toReal_eLpNorm]
  norm_num

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hn : Tendsto N atTop atTop) (hs : ∀ i, 0 < mesh N J i)
    (hY : ∀ i, (F i).Y = window ν hS f (hs i)) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ‖Line.read ν (F i).Y‖ ≤ C ∧
      ∀ j : Fin 3, (N i:ℝ) * ‖Line.read ν (Window.diff [j] (F i).Y)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := Window.sample_bound hν hS hf windows.outer.admissible 2 (by decide)
  refine ⟨C,hC,?_⟩
  filter_upwards [(mesh_late hn J).eventually h] with i hi
  rw [hY]
  constructor
  · rw [norm_eq]
    simpa only [List.length_nil,pow_zero,one_mul,Window.diff_nil,window] using
      hi (hs i) [] (by decide)
  intro j
  have hle : (N i:ℝ) ≤ mesh N J i := by
    exact_mod_cast Nat.le_mul_of_pos_left (N i) (by positivity : 0 < 4 * 2^(J i))
  refine (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans ?_
  rw [norm_eq]
  simpa only [List.length_cons,List.length_nil,Nat.zero_add,pow_one,window] using
    hi (hs i) [j] le_rfl

theorem detector (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hn : Tendsto N atTop atTop) (hs : ∀ i, 0 < mesh N J i)
    (hY : ∀ i, (F i).Y = window ν hS f (hs i)) (hd : 0 < d)
    (hl : ∀ᶠ i in atTop, d * (row ν (N i) (U i)).D (J i) ≤ (F i).H) :
    ∃ C : ℝ, Line.Detector ν N J U F d C := by
  obtain ⟨C,hC,h⟩ := bound hν hS hf hn hs hY
  refine ⟨C,hd,hC,?_⟩
  filter_upwards [h,hl] with i hi hle
  refine ⟨?_,?_,hi.1,hi.2,hle⟩
  · rw [hY]; exact scalar ν hS f (hs i)
  rw [hY]
  exact outside_dyadic ν hS f N J i (hs i)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far
