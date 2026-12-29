module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Exchange.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Preparation

/-! Propagate the two distant heat tests to all physical matrix elements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light (Index mesh)
open Light.Ultra (operator operators vector)
open Light.Plane (nested nested_le Hilbert toWhole observe time count family Whole)
open Cone.Ray (Ambient smooth)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "obs" => observe hν (nested_le U hW) ht
local notation "ρX" => Light.Edge.genuine ν W

open Cone.Ray (Beyond move regular)
open Light.Plane (Discrete Prepared)
local notation "R₀" => regular hν (nested_le U hW) t
local notation "heat" => time hν (nested_le U hW) ht (((1 : ℝ) : ℂ) * Complex.I)

/-- One fixed positive heat time on either end suffices. -/
def Compared (t : ℕ → ℝ) (i : Fin 2) (b : Bool) (A B : Ambient ν U →L[ℂ] Ambient ν U) : Prop :=
  ∀ {ξ η : Light.Ultra.sections (family ν)}, Discrete hν t ξ → Discrete hν t η →
    ∃ C : ℝ, ∀ p q, Beyond U t C p → Beyond U t C q →
      let x := move hν U i b p (smooth hν U (count t 1) (vector U ξ))
      let y := move hν U i b q (smooth hν U (count t 1) (vector U η))
      Tendsto (fun s : ℝ => ⟪x,A (smooth hν U (count t s) (B y))⟫ -
        ⟪x,B (smooth hν U (count t s) (A y))⟫) (𝓝[>] 0) (𝓝 0)

variable {i : Fin 2} {b : Bool}


theorem compare_zero {A B : Ambient ν U →L[ℂ] Ambient ν U} (hc : Compared hν t i b A B)
    (x : H) (hx : Prepared hν (nested_le U hW) ht x)
    (y : H) (hy : Prepared hν (nested_le U hW) ht y) :
    ⟪J (heat x),gap A R₀ B (J (heat y))⟫ = 0 := by
  apply Cone.Ray.heated hν i b ht hW (zero_lt_one : (0 : ℝ) < 1) x y
  obtain ⟨ξ,hξ,ex⟩ := Light.Plane.prepared_discrete hν hW ht hx
  obtain ⟨η,hη,ey⟩ := Light.Plane.prepared_discrete hν hW ht hy
  rw [Light.Plane.toWhole_heat hν hW ht zero_lt_one,
    Light.Plane.toWhole_heat hν hW ht zero_lt_one,← ex,← ey]
  obtain ⟨C,h⟩ := hc hξ hη
  exact ⟨C,fun p q hp hq => gap_zero hν hW ht (h p q hp hq)⟩


theorem commute {B : ℕ → Whole ν →L[ℂ] Whole ν} (hB : ∀ n, ‖B n‖ ≤ 1)
    {P : Light.Patch} {X : operators Light.Wave.Layer}
    (hP : Light.Plane.Framed (nested U W) t P) (hX : Light.Wave.On (nested U W) P X)
    (hx : ∀ᶠ p : Index in nested U W, star (X.val p) = X.val p)
    (hc : Compared hν t i b (operator U (Transfer.whole B hB)) (operator U (ρX X))) :
    Commute (obs (Transfer.layer B hB)) (obs X) := by
  unfold Commute SemiconjBy
  apply Cone.Ray.prepared_ext hν (nested_le U hW) ht (zero_lt_one : (0 : ℝ) < 1)
  intro x h₁ y h₂
  have he := projected J (read_inner hν hW ht hB) (Cone.Ray.regular_inner hν (nested_le U hW) t)
    (row_star hν hW hx) (obs_star hν hW ht hx) (regular_read hν hW ht hP hX) (heat x) (heat y)
  exact sub_eq_zero.mp (he.symm.trans (compare_zero hν hW ht hc x h₁ y h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange
end
