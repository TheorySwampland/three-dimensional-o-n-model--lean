module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Answer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Dipole

/-! The transverse reading is even, while the two collinear
readings have opposite offsets. The half-turn labels refer
to the fixed coordinate, and the dipole lies in its plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial hiding step shrink
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open NonGaussian.Pairing
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ} {z : Point 2}

variable {i j : Fin 3} {t : ℝ}

theorem polar (i : Fin 3) (b : Bool) (ht : UnitRadius t) :
    radius (axis i - (1/2:ℝ) • (t • signed b (site i))) = 1 - signed b (shrink*t) := by
  have hu : radius (axis (d := 2) i) = 1 := by simp [radius,axis,Pi.single_apply]
  have hp : 0 ≤ 1 - signed b (shrink*t) := by
    cases b <;> simp [signed,shrink] <;> linarith only [ht.1,ht.2]
  have he : axis i - (1/2:ℝ) • (t • signed b (site i)) =
      (1 - signed b (shrink*t)) • axis i := by
    cases b <;> simp [signed,shrink,site] <;> module
  rw [he,radius_smul hp,hu,mul_one]

theorem transverse (hi : i ≠ j) (t : ℝ) :
    radius (axis i - (1/2:ℝ) • (t • location j)) =
      radius (axis i - (1/2:ℝ) • (t • (-location j))) := by
  unfold radius
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  by_cases hl : l = i
  · subst l
    simp [location,axis,Pi.single_eq_of_ne hi]
  simp [axis,Pi.single_eq_of_ne hl]

theorem half_site (i j : Fin 3) :
    half i (site j) = if i = j then site j else -site j := by
  ext l
  rw [half_apply]
  by_cases hl : l = j
  · subst l
    by_cases hi : i = j <;> simp [hi,eq_comm]
  split_ifs <;> simp [site,axis,Pi.single_eq_of_ne hl]

theorem flip_site (h : Geometry K Δ) (i j : Fin 3) :
    Leg.flip K Δ i (pole K Δ (site j)) =
      pole K Δ (if i = j then site j else -site j) := by
  rw [Leg.flip,h.turn_pole (site_ne _) (site_inside _) (pair_lt i).ne,← half_site]
  rfl

theorem balanced_site (h : Geometry K Δ) (hi : i ≠ j) :
    Balanced j (pole K Δ (site i)) := by
  filter_upwards [Stress.Fusion.Odd.Layer.eventually_unit] with t ht
  have he : Leg.flip K Δ i (pole K Δ (location j)) = pole K Δ (-location j) :=
    h.pole_pair (pair_lt i).ne (pair_of_ne hi.symm) true
  have hh := h.flip_inner i (pole K Δ (site i))
    (flow (magneticExtension K) Δ t (pole K Δ (location j)))
  rw [flip_site h,ite_eq_left rfl,h.flip_flow ht,he] at hh
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
