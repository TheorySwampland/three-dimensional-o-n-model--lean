module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Plane

/-! The conditional means on any common reflection plane preserve
pointwise domination. Each nonnegative test in the full plane Hilbert
space therefore sees the source and all of its portions in order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Wall (Observable)
open Stiffness.Markov (given)
open Positive.Transfer (plane)
open Positive.Cross (Space wave wave_ae backward)
open scoped InnerProductSpace

variable {p r : ℕ} {X W : Observable}

theorem below_plane (h : DependsOn X (box r : Set Site)) (hp : r ≤ p) :
    DependsOn X (Stiffness.Markov.lower 2 (p:ℤ)) := by
  apply h.mono
  intro x hx
  exact (((Pressure.box_mem_iff _ _).mp hx 2).2).trans (Int.ofNat_le.mpr hp)

theorem Portion.plane_nonneg (hw : Portion X r W) (p : ℕ) :
    0 ≤ᵐ[vacuum] ⇑(wave p W) := by
  have h : 0 ≤ᵐ[vacuum] given Positive.Transfer.law (plane p) W :=
    condExp_nonneg (.of_forall hw.nonneg)
  filter_upwards [(backward p).quasiMeasurePreserving.ae h,wave_ae p W] with σ hσ he
  exact hσ.trans_eq he.symm

theorem Portion.plane_le (hw : Portion X r W) (p : ℕ) :
    ⇑(wave p W) ≤ᵐ[vacuum] ⇑(wave p X) := by
  have h : given Positive.Transfer.law (plane p) W ≤ᵐ[vacuum]
      given Positive.Transfer.law (plane p) X :=
    condExp_mono (Wall.integrable W) (Wall.integrable X) (.of_forall hw.le)
  filter_upwards [(backward p).quasiMeasurePreserving.ae h,wave_ae p W,wave_ae p X]
    with σ hσ he hf
  exact (he.trans_le hσ).trans_eq hf.symm

theorem plane_inner_nonneg {u v : Space} (hu : 0 ≤ᵐ[vacuum] ⇑u)
    (hv : 0 ≤ᵐ[vacuum] ⇑v) : 0 ≤ ⟪u,v⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hu,hv] with σ h₁ h₂
  rw [Real.inner_apply]
  exact mul_nonneg h₁ h₂

theorem Portion.plane_order (hw : Portion X r W) (p : ℕ) {z : Space}
    (hz : 0 ≤ᵐ[vacuum] ⇑z) :
    0 ≤ ⟪wave p W,z⟫_ℝ ∧ ⟪wave p W,z⟫_ℝ ≤ ⟪wave p X,z⟫_ℝ := by
  refine ⟨plane_inner_nonneg (hw.plane_nonneg p) hz,?_⟩
  rw [← sub_nonneg,← inner_sub_left]
  refine plane_inner_nonneg ?_ hz
  filter_upwards [hw.plane_le p,Lp.coeFn_sub (wave p X) (wave p W)] with σ hσ he
  exact (sub_nonneg.mpr hσ).trans_eq he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
