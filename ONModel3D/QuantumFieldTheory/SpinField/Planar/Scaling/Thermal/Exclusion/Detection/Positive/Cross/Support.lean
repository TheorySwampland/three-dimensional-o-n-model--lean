module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Readout
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Window

/-! At any fixed dyadic separation the two supports lie on opposite
sides of every wall in the first half of the gap. The estimate is
independent of the charge and the multiplying constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology
open Stress.Fixed.Construction.Displacement (coord_le)
open Wall (Pair Observable)
open Axial (far shifted)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {K : Family N Axial.width}
  {m j r : ℕ} {i : ι} {t d : ℝ} {U : ℕ × ι → Pair}

theorem geometry (hn : Tendsto N l atTop) (ht : 0 < t) (hy : 2*t < far m) :
    ∀ᶠ z : ℕ × ι in atTop.curry l,
      1 ≤ size (Axial.width z.1) (N z.2) ∧
      2 * radius (Axial.width z.1) (N z.2) ≤ ⌊t * N z.2⌋₊ ∧
      ⌊t * N z.2⌋₊ < 2^m * N z.2 := by
  have hm : t < (2:ℝ)^m := by
    rw [far,pow_succ] at hy
    linarith
  refine eventually_curry_iff.mpr ?_
  filter_upwards [Axial.width_limit.eventually_le_const (show 0 < t / 16 by positivity)]
    with j hj
  have hp := Axial.width_pos j
  have hg := ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop hp).eventually_ge_atTop 1
  filter_upwards [hg,(size_large hp hn).eventually_ge_atTop 1,hn.eventually_gt_atTop 0]
    with i hi hs hi'
  refine ⟨hs,(Positive.geometry hp (show 16 * Axial.width j ≤ t by linarith)
    (n := N i) hi).1,?_⟩
  apply Nat.floor_lt (by positivity : 0 ≤ t * N i) |>.mpr
  push_cast
  exact mul_lt_mul_of_pos_right hm (by positivity)

theorem inside {X : Observable}
    (hh : 1 ≤ size (Axial.width j) (N i))
    (hr : radius (Axial.width j) (N i) ≤ r)
    (hx : ∀ σ, X σ = Axial.width j ^ (-d) * sample K j i σ) :
    DependsOn X (box r : Set Site) := by
  intro σ τ e
  rw [hx,hx]
  exact congrArg _ ((read_depends hh (K j i)).mono
    (Finset.coe_subset.mpr (Critical.Cut.box_subset hr)) e)

theorem outside {Y : Observable}
    (hh : 1 ≤ size (Axial.width j) (N i))
    (hr : radius (Axial.width j) (N i) + r < 2 * (2^m * N i))
    (hy : ∀ σ, Y σ = far m ^ (2*d) * shifted N K d (far m) j i σ) :
    DependsOn Y (box r : Set Site)ᶜ := by
  intro σ τ e
  rw [hy,hy,Axial.shifted_eq,Axial.shifted_eq]
  refine congrArg _ (congrArg _ ?_)
  apply read_depends hh (transpose (K j i))
  intro x hx
  refine e (Axial.origin (2^m*N i)+x) ?_
  intro hz
  have hu := (coord_le hx 2).1
  have hv := (coord_le hz 2).2
  simp only [Axial.origin,Pi.add_apply,Pi.single_eq_same] at hv
  unfold radius at hr
  omega

theorem Readout.support (h : Readout l N d K m U)
    (hn : Tendsto N l atTop) (ht : 0 < t) (hy : 2*t < far m) :
    ∀ᶠ z : ℕ × ι in atTop.curry l,
      DependsOn (U z).X (box ⌊t * N z.2⌋₊ : Set Site) ∧
      DependsOn (U z).Y (box ⌊t * N z.2⌋₊ : Set Site)ᶜ := by
  filter_upwards [h,geometry hn ht hy] with z hz hs
  obtain ⟨hh,hl,hu⟩ := hs
  exact ⟨inside (K := K) (d := d) hh (by omega) hz.1,
    outside (K := K) (d := d) (m := m) hh (by omega) hz.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
