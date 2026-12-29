module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Step
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Strip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
import Mathlib.Tactic.Linarith

/-! Relative to the translated point, reflecting the entire inner
record puts it strictly outside the annulus used for prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Rotation (chart_injective mirrorPair)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Plate.Lattice (negative square polynomial)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}

def boxAt (s : Spacing) := box ⌊16/(lens s).val⌋₊

def displaced (s : Spacing) (x : Site) := θ (origin s + x) - origin s

def large (s : Spacing) : ℕ :=
  (boxAt s).sup fun x => ⌈‖displaced s x‖⌉₊

def swap (s : Spacing) (V : Ω → ℝ) (σ : Ω) := V (σ ∘ displaced s)

variable {V : Ω → ℝ}

private theorem past (s : Spacing) :
    (⌊16/(lens s).val⌋₊ : ℤ) < -origin s 0 := by
  have hp := s.property
  have hf : (origin s 0 : ℝ) ≤ -1 / s.val := by
    simpa only [origin,Collision.cell,axisPoint,Pi.single_eq_same] using Int.floor_le (-1 / s.val)
  have hg := Nat.floor_le (show 0 ≤ 16 / (lens s).val from div_nonneg
    (by norm_num) (lens s).property.le)
  have hx := (le_div_iff₀ (lens s).property).mp hg
  rw [lens_val] at hx ⊢
  have he : (↑⌊16/(32*s.val)⌋₊ : ℝ) < -(origin s 0 : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hx,(le_div_iff₀ hp).mp hf]
  exact_mod_cast he

theorem swap_continuous (s : Spacing) (hV : Continuous V) :
    Continuous (swap s V) :=
  hV.comp (continuous_pi fun _ => continuous_apply _)

theorem swap_depends (a : ℕ → Spacing) (k : ℕ) (h : DependsOn V (boxAt (a k) : Set Site)) :
    DependsOn (swap (a k) V)
      (Infrared.Panel.outer (lens ∘ a) (large ∘ a) k : Set Site) := by
  intro σ τ hστ
  apply h
  intro x hx
  apply hστ
  let s := a k
  refine Finset.mem_sdiff.mpr ⟨mem_box_norm.mpr ((Nat.le_ceil _).trans ?_),?_⟩
  · exact Nat.cast_le.mpr (Finset.le_sup (f := fun x => ⌈‖displaced s x‖⌉₊) hx)
  intro hin
  have hu : displaced s x 0 ≤ (↑(16 * ⌊(lens s).val⁻¹⌋₊ : ℕ) : ℤ) :=
    ((Pressure.box_mem_iff _ _).mp hin 0).2
  have hd : 16 * ⌊(lens s).val⁻¹⌋₊ ≤ ⌊16/(lens s).val⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (inv_nonneg.mpr (lens s).property.le))
      (by norm_num)
  have h₁ : x 0 ≤ (⌊16/(lens s).val⌋₊ : ℤ) := ((Pressure.box_mem_iff _ _).mp hx 0).2
  have h₂ := past s
  simp only [displaced,Pi.sub_apply,axisReflection,Function.update_self,Pi.add_apply] at hu
  omega

theorem behind_negative (s : Spacing) (hV : Continuous V)
    (hs : DependsOn V (boxAt s : Set Site)) : negative (behind s V) := by
  refine ⟨hV.comp (continuous_shift (origin s)),move (origin s) (boxAt s),?_,?_⟩
  · intro x hx
    have hin : x - origin s ∈ boxAt s :=
      (mem_move (origin s) (x - origin s)).mp (by rw [add_comm,sub_add_cancel]; exact hx)
    have hh : (x - origin s) 0 ≤ (⌊16/(lens s).val⌋₊ : ℤ) :=
      ((Pressure.box_mem_iff _ _).mp hin 0).2
    rw [Pi.sub_apply] at hh
    have h₀ := past s
    omega
  intro σ τ he
  exact hs fun x hx => he (origin s + x) ((mem_move _ _).mpr hx)

theorem square_behind (d : Length.Band) (s : Spacing) (hV : Continuous V) :
    square d (behind s V) = ∫ σ, V σ * swap s V σ ∂(XY.freeState d).toMeasure := by
  have hc := (hV.mul (swap_continuous s hV)).measurable
  erw [← Stiffness.Stem.integral_shift (Length.input d).reflected.stationary (origin s) hc]
  have he (σ : Ω) : shift (origin s) σ ∘ displaced s = shift (origin s) (σ ∘ θ) := by
    funext x
    simp only [Function.comp_apply,displaced,shift,add_comm (origin s) (_ - _),sub_add_cancel]
  exact integral_congr_ae (Eventually.of_forall fun σ => by
    change V (shift (origin s) σ) * V (shift (origin s) (σ ∘ θ)) =
      V (shift (origin s) σ) * V (shift (origin s) σ ∘ displaced s)
    rw [he])

theorem behind_fourth (d : Length.Band) (s : Spacing) (hV : Continuous V) :
    (∫ σ, (behind s V σ)^4 ∂(XY.freeState d).toMeasure) =
      ∫ σ, (V σ)^4 ∂(XY.freeState d).toMeasure :=
  Stiffness.Stem.integral_shift (Length.input d).reflected.stationary (origin s) (hV.pow 4).measurable

theorem behind_second (d : Length.Band) (s : Spacing) (hV : Continuous V) :
    square d (behind s V) ≤ ∫ σ, (V σ)^2 ∂(XY.freeState d).toMeasure :=
  (Plate.Lattice.reflected_le_second d (hV.comp (continuous_shift (origin s)))).trans_eq
    (Stiffness.Stem.integral_shift (Length.input d).reflected.stationary (origin s)
      (hV.pow 2).measurable)

open Planar.Recovery (location)
open Infrared.Moving (Cell annulus sample)

theorem box_mem {s : Spacing} {x : Site} (h : ‖location (lens s) x‖ ≤ 16) :
    x ∈ boxAt s := by
  have hu : ‖x‖ ≤ 16/(lens s).val := by
    rw [show ‖location (lens s) x‖ = (lens s).val * ‖x‖ by exact norm_sample_site _ _] at h
    exact (le_div_iff₀ (lens s).property).mpr (by rwa [mul_comm])
  rw [boxAt,mem_box_norm,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro j
  have hj := (norm_le_pi_norm x j).trans hu
  rw [Int.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hj ⊢
  exact Nat.cast_le.mpr (Nat.le_floor hj)

theorem layer_subset {s : Spacing} (h : (lens s).val ≤ 1) :
    Forecast.layer (lens s) (3/2) ⊆ boxAt s := by
  intro x hx
  have hu := Forecast.upper (by norm_num : (1:ℝ) ≤ 3/2) (by norm_num) hx
  exact box_mem (by linarith only [hu,h])

theorem annular_depends (hS : IsRawField S) (s z : Spacing) (X : Cell annulus) :
    DependsOn (sample hS (lens s) z X.row) (boxAt s : Set Site) := by
  have hsite (j : Fin X.n) (x : Site) (hx : location (lens s) x ∈ tsupport ⇑(X.test j)) :
      x ∈ boxAt s := box_mem (((X.inside j).2 hx).2.le.trans (by norm_num))
  intro σ τ heq
  apply congrArg X.rule
  refine funext fun (j : Fin X.n) => ?_
  simp only [smul_apply,smul_eq_mul]
  congr 1
  apply ((lattice_scaled hS (fun _ => z) (lens s)).2 σ _).unique
  apply ((lattice_scaled hS (fun _ => z) (lens s)).2 τ _).congr_fun
  intro x
  by_cases hx : location (lens s) x ∈ tsupport ⇑(X.test j)
  · rw [heq x (hsite j x hx)]
  have hz : X.test j (location (lens s) x) = 0 :=
    Function.notMem_support.mp fun h => hx (subset_tsupport _ h)
  have hz' : componentTest (N := 2) (X.color j) (X.test j) (location (lens s) x) = 0 := by
    exact (componentTest_apply (N := 2) (X.color j) (X.test j) _).trans (by rw [hz,zero_smul])
  unfold location at hz'
  erw [hz']
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
end
