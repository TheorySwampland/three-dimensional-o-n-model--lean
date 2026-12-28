module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Data
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Specification
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Moment
import Mathlib.Tactic.Abel

/-! The finite original-lattice table and the bound by the aligned boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (betaChi)
open NonGaussian.Bridge.Prediction (coord coord_cont continuous_splice)
open NonGaussian.Charge.Tail (radius radius_le radius_sub)
open Thermal.Dose (arm arm_charge)
open scoped InnerProductSpace

variable {Λ U : Finset Site} {β : ℝ} {x y z : Site} {r t : ℕ}

def gap (x y : Site) := radius (y-x)

theorem gap_cast (x y : Site) : (gap x y : ℝ) = dist y x := radius_sub y x

theorem gap_self (x : Site) : gap x x = 0 := by
  have h : (gap x x : ℝ) = 0 := by rw [gap_cast,dist_self]
  exact_mod_cast h

theorem gap_symm (x y : Site) : gap x y = gap y x := by
  have h : (gap x y : ℝ) = gap y x := by rw [gap_cast,gap_cast,dist_comm]
  exact_mod_cast h

theorem gap_triangle (x y z : Site) : gap x z ≤ gap x y + gap y z := by
  have h : (gap x z : ℝ) ≤ (gap x y : ℝ) + gap y z := by
    rw [gap_cast,gap_cast,gap_cast,add_comm]
    exact dist_triangle _ _ _
  exact_mod_cast h

theorem gap_le : gap x y ≤ r ↔ y ∈ move x (box r) := by
  rw [gap,radius_le,← mem_move x,show x + (y-x) = y by abel]

theorem surround (x : Site) (r : ℕ) :
    neighborhood (move x (box r)) ⊆ move x (box (r+1)) :=
  (XY.Current.Packing.neighborhood_move_subset x _).trans (Finset.map_subset_map.mpr
    (Critical.Activation.neighborhood_box r))

theorem move_inside (h : gap x y + t ≤ r) : move y (box t) ⊆ move x (box r) := by
  intro z hz
  rw [← gap_le] at hz ⊢
  exact (gap_triangle x y z).trans ((Nat.add_le_add_left hz _).trans h)

def siteTest (x : Site) (i : Fin 2) : C(SpinConfiguration 2, ℝ) :=
  ⟨coord i x,coord_cont i x⟩

theorem site_bound (hβ : β ∈ Set.Icc 0 betaChi) (hx : x ∈ U) (i : Fin 2)
    (σ : SpinConfiguration 2) : |resample β U (siteTest x i) σ| ≤ arm betaChi U x := by
  let a : ↥U := ⟨x,hx⟩
  let e : Spin 2 := ⟨EuclideanSpace.single i 1, by
    rw [Metric.mem_sphere,dist_zero_right]
    erw [EuclideanSpace.single,PiLp.norm_single,norm_one]⟩
  let p := XY.evaluation a
  let μ := updateLaw β U σ
  have he : siteTest x i = observe (XY.chargeTest p (XY.point e)⁻¹) := by
    ext τ
    change (τ x).val i = XY.re (XY.point (τ x) * (XY.point e)⁻¹)
    rw [← div_eq_mul_inv, ← XY.inner_eq]
    simp only [e]
    erw [EuclideanSpace.inner_single_right]
    simp
  obtain ⟨u,hu⟩ := XY.exists_align (XY.moment μ p)
  rw [he,← integral_updateLaw,arm_charge betaChi a]
  change |readings μ (observe (XY.chargeTest p (XY.point e)⁻¹))| ≤ _
  calc
    _ ≤ ‖XY.moment μ p‖ := by
      rw [XY.readings_charge]
      simpa only [norm_mul, Circle.norm_coe, mul_one] using
        Complex.abs_re_le_norm (XY.moment μ p * (((XY.point e)⁻¹ : Circle) : ℂ))
    _ = readings μ (observe (XY.chargeTest p u)) := by
      rw [XY.readings_charge, hu, Complex.ofReal_re]
    _ ≤ _ := by
      simp only [μ, readings, XY.plusLaw, integral_updateLaw]
      exact XY.resample_charge_le hβ.1 hβ.2 (Finset.Subset.refl U) p u σ

theorem site_local (β : ℝ) (hx : x ∈ U) (i : Fin 2) {σ τ : SpinConfiguration 2}
    (he : ∀ x ∈ neighborhood U, σ x = τ x) :
    resample β U (siteTest x i) σ = resample β U (siteTest x i) τ := by
  have ht (η : Pattern 2 U) :
      siteTest x i (fillRegion U σ η) = siteTest x i (fillRegion U τ η) := by
    change (fillRegion U σ η x).val i = (fillRegion U τ η x).val i
    simp [fillRegion,hx]
  simp only [resample,finiteExpectation,ht,weight_eq_of_neighborhood he]

variable {ι : Type} [Fintype ι]

def frame (A : Bridge.Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ) :
    Frame (Pattern 2 Λ) ↥Λ ι where
  d x y := gap x.val y.val
  self _ := gap_self _
  symm _ _ := gap_symm _ _
  triangle _ _ _ := gap_triangle _ _ _
  agree x σ τ := σ x = τ x
  spin x c σ := coord c x (splice D σ ξ)
  test x c := by
    refine ⟨((coord_cont c x).comp ((continuous_splice D).comp
      (continuous_id.prodMk continuous_const))).measurable, fun σ => ?_⟩
    exact (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le (splice D σ ξ x).val c).trans_eq (norm_eq_of_mem_sphere _))
  local_spin x σ τ he c := by
    by_cases hx : x ∈ D <;> simp [coord,splice,hx,he]
  site := A.atSite
  color := A.color
  amp := A.amp

theorem table_eq (A : Bridge.Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ) :
    (frame A D ξ).table Finset.univ = A.input D ξ := by
  funext σ k
  rw [Frame.table,ite_eq_left (Finset.mem_univ k)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
