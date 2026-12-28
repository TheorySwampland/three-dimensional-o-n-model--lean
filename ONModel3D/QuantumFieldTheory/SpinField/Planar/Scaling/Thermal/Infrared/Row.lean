module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Joint
import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! One underlying free lattice row and the wall comparison needed to
place the covariance and both wall predictions in the same units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

/-- All tests at one mesh use the same whole-lattice state, raw field,
and magnetic unit. -/
structure Row where
  β : ℝ
  n : ℕ
  pos : 0 < n
  S : LatticeFamily
  raw : IsRawField S
  z : UnitFn

namespace Row

variable (R : Row)

def state : State := XY.freeState R.β

def field : FieldLaw 2 := law R.state R.S R.z (reciprocal R.n R.pos)

def radius (s : ℝ) : ℕ := ⌊(R.n : ℝ) * s⌋₊

def cube (s : ℝ) : State := XY.freeLaw R.β (box (4 * R.radius s))

def boundary (s : ℝ) : Finset Site := box (R.radius s) \ box (R.radius s - 1)

def probe (G : ℝ → ℝ) (H : Dipole) (r : ℝ) : Observable :=
  inner R.state R.raw R.z (reciprocal R.n R.pos) G H r

def test (G : ℝ → ℝ) (A : Dipole) (s : ℝ) : Observable :=
  outer R.raw R.z (reciprocal R.n R.pos) G A s

def prediction (G : ℝ → ℝ) (H : Dipole) (r s : ℝ) : Observable :=
  predict R.β (R.radius s) (R.probe G H r)

/-- The actual free-wall first moment in Ir3. -/
def cost (G : ℝ → ℝ) (H : Dipole) (r s : ℝ) : ℝ :=
  freePrediction R.β (R.radius s) (R.probe G H r)

theorem cost_nonneg (G : ℝ → ℝ) (H : Dipole) (r s : ℝ) :
    0 ≤ R.cost G H r s := freePrediction_nonneg ..

theorem radius_pos {s : ℝ} (hs : 1 ≤ s) : 0 < R.radius s := by
  apply Nat.floor_pos.mpr
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast R.pos) hs

theorem radius_mono : Monotone R.radius := fun _ _ h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem probe_centered (G : ℝ → ℝ) (H : Dipole) (r : ℝ) :
    ∫ σ, R.probe G H r σ ∂R.state.toMeasure = 0 := integral_inner ..

theorem pairing (G : ℝ → ℝ) (H : Dipole) {A : Dipole} (hA : A.Outside)
    (r : ℝ) {s : ℝ} (hs : 0 < s) :
    covariance R.field G H A r s =
      ∫ σ, R.prediction G H r s σ * R.test G A s σ ∂R.state.toMeasure := by
  rw [field, ← integral_inner_outer]
  exact integral_predict_outer R.β (R.radius s) _ _ (outer_fill R.raw R.z R.pos G hA hs)

theorem prediction_depends (G : ℝ → ℝ) {H : Dipole} (hH : H.Inside)
    (hn : 3 ≤ R.n) {r s : ℝ} (hr : 1 ≤ r) (hs : r ≤ s) :
    DependsOn (R.prediction G H r s) (R.boundary s : Set Site) := by
  have hX : DependsOn (R.probe G H r) (box (R.radius s - 1) : Set Site) :=
    inner_depends R.state R.raw R.z hn G hH hr hs
  obtain ⟨F, hF⟩ := Stiffness.Decouple.exists_observe hX
  rw [prediction, ← hF]
  have hp := R.radius_pos (hr.trans hs)
  refine (Stiffness.Window.dependsOn_resample R.β (Finset.Subset.refl _) F).mono ?_
  exact Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff
    ((Activation.neighborhood_box _).trans (Cut.box_subset (by omega))) (Finset.Subset.refl _))

/-- Two fixed-ratio comparisons only for observations of the wall.
The second test is the absolute value of the separated outer word. -/
def Separated (G : ℝ → ℝ) (A : Dipole) (s D : ℝ) : Prop :=
  ∀ F : Observable, DependsOn F (R.boundary s : Set Site) →
    (∫ σ, |F σ| ∂(R.cube (2*s)).toMeasure) ≤ D * ∫ σ, |F σ| ∂(R.cube s).toMeasure ∧
    (∫ σ, |F σ| * |R.test G A s σ| ∂R.state.toMeasure) ≤ D * ∫ σ, |F σ| ∂(R.cube s).toMeasure

variable {R} {G : ℝ → ℝ} {H A : Dipole} {r s D : ℝ}

theorem Separated.compare (h : R.Separated G A s D) (hH : H.Inside) (hA : A.Outside)
    (hn : 3 ≤ R.n) (hr : 1 ≤ r) (hs : r ≤ s) :
    |covariance R.field G H A r s| ≤ D * R.cost G H r s ∧
      R.cost G H r (2*s) ≤ D * R.cost G H r s := by
  have hs₁ := hr.trans hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have h2 : s ≤ 2*s := le_mul_of_one_le_left hs₀.le one_le_two
  obtain ⟨hu, hv⟩ := h _ (R.prediction_depends G hH hn hr hs)
  refine ⟨?_, (freePrediction_le_inner R.β (R.radius_pos (hs₁.trans h2))
    (R.radius_mono h2) (R.probe G H r)).trans hu⟩
  rw [R.pairing G H hA r hs₀]
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul]
  exact hv

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
