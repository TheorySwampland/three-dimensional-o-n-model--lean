module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Total

/-! After closing the heat gap, analytic continuation in the two
endpoint positions extends the distant comparison to the full
physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Loop.Time
open Light (Index mesh)
open Light.Ultra (operator operators vector)
open Light.Plane (nested nested_le count)
open Light.Recover (pullback pullback_inner)
open Surface.Plane (Hilbert toWhole observe time)
open Surface.Plane.Cone.Ray (Ambient smooth)
open Recovery.Plane.Sheet.Exchange (gap gap_inner projected)
open scoped ComplexInnerProductSpace
open Recovery.Plane.Cone.Ray (Beyond ext_of_total)
open Surface.Plane (Discrete time_dense discrete_total)
open Surface.Plane.Cone.Ray (move heated)
open scoped Topology

variable (χ : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert χ (nested_le U hW) ht
local notation "J" => toWhole χ hW ht
local notation "obs" => observe χ (nested_le U hW) ht
local notation "ρX" => Surface.Plane.Edge.genuine χ W
local notation "R₀" => regular χ (nested_le U hW) t
local notation "A₁" => time χ (nested_le U hW) ht (((1:ℝ):ℂ) * Complex.I)

def Compared (t : ℕ → ℝ) (i : Fin 2) (b : Bool) (A B : Ambient χ U →L[ℂ] Ambient χ U) : Prop :=
  ∀ {ξ η : Light.Ultra.sections (Surface.Plane.family χ)}, Discrete χ t ξ → Discrete χ t η →
    ∃ C : ℝ, ∀ p q, Beyond U t C p → Beyond U t C q →
      let x := move χ U i b p (smooth χ U (count t 1) (vector U ξ))
      let y := move χ U i b q (smooth χ U (count t 1) (vector U η))
      Tendsto (fun s : ℝ => ⟪x,A (smooth χ U (count t s) (B y))⟫ -
        ⟪x,B (smooth χ U (count t s) (A y))⟫) (𝓝[>] 0) (𝓝 0)

variable {i : Fin 2} {b : Bool}

theorem commute {A : Ambient χ U →L[ℂ] Ambient χ U}
    {P : Light.Patch} {X : operators Light.Wave.Layer}
    (hP : Light.Plane.Framed (nested U W) t P) (hX : Light.Wave.On (nested U W) P X)
    (hx : ∀ᶠ p : Index in nested U W, star (X.val p) = X.val p)
    (hc : Compared χ t i b A (operator U (ρX X))) :
    Commute (pullback J A) (obs X) := by
  unfold Commute SemiconjBy
  apply ext_of_total (discrete_total χ hW ht)
    (time_dense χ (nested_le U hW) ht (zero_lt_one : (0 : ℝ) < 1))
  rintro x ⟨ξ,hξ,ex⟩ y ⟨η,hη,ey⟩
  have he := projected J (pullback_inner J A) (regular_inner χ (nested_le U hW) t)
    (row_star χ hW hx) (obs_star χ hW ht hx) (regular_read χ hW ht hP hX) (A₁ x) (A₁ y)
  refine sub_eq_zero.mp (he.symm.trans ?_)
  apply heated χ i b ht hW (zero_lt_one : (0 : ℝ) < 1) x y
  rw [Surface.Plane.toWhole_heat χ hW ht zero_lt_one,
    Surface.Plane.toWhole_heat χ hW ht zero_lt_one,← ex,← ey]
  obtain ⟨C,h⟩ := hc hξ hη
  exact ⟨C,fun p q hp hq => gap_zero χ hW ht (h p q hp hq)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow
end
