module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio

/-! One source at the origin and a finite list of observations on
disjoint cubes. All prediction costs use the critical free boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost heatedPinning)

abbrev Probe := Stress.Fixed.Observable

def Pin (C : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C

theorem pin (h : Current.BoundedTwist) : ∃ C > (0 : ℝ), Pin C := by
  obtain ⟨C, hC, hc⟩ := heatedPinning h
  exact ⟨C, hC, fun r hr => (hc _ NonGaussian.Threshold.betaChi_pos.le le_rfl r hr).1⟩

/-- Bounds for one localized reading in the free prediction norm. -/
structure Local (F : Probe) (r : ℕ) (M : ℝ) : Prop where
  bounded : IsBoundedObservable F
  depends : DependsOn F (box r : Set Site)
  predict : prediction F r ≤ M

variable {I : Type} {s : ℕ} {z : I → Site} {r : I → ℕ} {C M : ℝ} {X : Probe}
  {F : I → Probe} {Y : I → ℝ}

theorem Local.nonneg (h : Local X s M) : 0 ≤ M :=
  (Stress.Fixed.prediction_nonneg X s).trans h.predict

/-- Clearances include the two lattice steps of rounding margin. -/
structure Cubes (s : ℕ) (z : I → Site) (r : I → ℕ) : Prop where
  positive : 0 < s
  size : ∀ i, 0 < r i
  origin : ∀ i, 4 * (s : ℝ) + 4 * r i + 2 < ‖z i‖
  apart : Pairwise fun i j => 4 * (r i : ℝ) + 4 * r j + 2 < dist (z i) (z j)

theorem Cubes.subset (h : Cubes s z r) (U : Finset I) :
    Cubes s (fun i : ↥U => z i) (fun i => r i) :=
  ⟨h.positive, fun i => h.size i, fun i => h.origin i,
    fun _ _ hne => h.apart (fun he => hne (Subtype.ext he))⟩

variable [Fintype I]

def mixed (X : Probe) (z : I → Site) (F : I → Probe) : ℝ :=
  ∫ σ, X σ * ∏ i, F i (QFTInfra.Lattice.MaximalCorrelation.translate (z i) σ) ∂vacuum

theorem Cubes.product (h : Cubes s z r) (hC : 0 < C) (hc : Pin C)
    (hx : Local X s M) (hf : ∀ i, Local (F i) (r i) (Y i)) :
    |mixed X z F| ≤ C * M * ∏ i, C * Y i := by
  classical
  let Z := fun j : Option I => j.elim 0 z
  let R := fun j : Option I => j.elim s r
  let G := fun j : Option I => j.elim X F
  let W := fun j : Option I => j.elim M Y
  have hb (j : Option I) : Local (G j) (R j) (W j) := by
    cases j with
    | none => exact hx
    | some i => exact hf i
  have hr (j : Option I) : 0 < R j := by
    cases j with
    | none => exact h.positive
    | some i => exact h.size i
  have hz : Thermal.Dose.Prediction.Clear Z R Finset.univ := by
    intro i _
    refine ⟨hr i, ?_⟩
    intro j hij
    rcases i with _ | i <;> rcases j with _ | j
    · exact (hij rfl).elim
    · simpa [R, Z] using h.origin j
    · simpa [R, Z, add_comm (4 * (s : ℝ)) (4 * r i)] using h.origin i
    · exact h.apart (fun he => hij (congrArg some he))
  have ht := Thermal.Dose.Prediction.product
    (XY.freeState_free NonGaussian.Threshold.betaChi_pos.le) hC (fun j _ => hc _ (hr j))
    hz (fun j => (hb j).bounded)
    (fun j => by rw [max_eq_right (hr j)]; exact (hb j).depends)
    (Y := fun j => C * W j) (fun j => mul_nonneg hC.le (hb j).nonneg)
    (fun j _ => mul_le_mul_of_nonneg_left (hb j).predict hC.le)
    (fun j hj => (hj (Finset.mem_univ j)).elim)
  have hzero (σ : SpinConfiguration 2) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext i
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  simpa only [Fintype.prod_option, Z, R, G, W, Option.elim_none, Option.elim_some,
    hzero, mixed, vacuum] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
