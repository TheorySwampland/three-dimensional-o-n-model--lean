module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Enclose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The physical vacuum separates each bounded window once the axial time test is available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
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
local notation "τ" => time hν (nested_le U hW) ht
local notation "Ω" => Light.Plane.origin hν (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

open Light.Plane (origin Prepared localNet rectangle)
open Cone.Physical
local notation "net" => localNet hν hV ht
local notation "tr[" u "]" => shift hν hW ht u
local notation "nullOn" => Kills hν hV ht
theorem return_zero {s : ℝ} (hs : 0 < s) (x : H) (f : H →L[ℂ] ℂ)
    (h : ∀ᶠ u : ℝ in atTop, f (tr[(u:ℂ)] (τ ((s:ℂ)*Complex.I) x)) = 0) :
    f (τ ((s:ℂ)*Complex.I) x) = 0 := by
  let d := s / 8388608
  have hd : 0 < d := by dsimp only [d]; positivity
  have he : 8388608 * ‖(d:ℂ)‖ ≤ s := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    dsimp only [d]
    linarith
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  obtain ⟨N,hN⟩ := exists_nat_ge (r/d)
  have go (n : ℕ) (hz : ∀ u : ℝ, (n:ℝ)*d ≤ u →
      f (tr[(u:ℂ)] (τ ((s:ℂ)*Complex.I) x)) = 0) :
      f (τ ((s:ℂ)*Complex.I) x) = 0 := by
    induction n with
    | zero =>
      have hc := hz 0 (by simp)
      simpa only [Complex.ofReal_zero,shift_zero,one_apply_eq_self] using hc
    | succ n ih =>
      apply ih
      intro u hu
      apply read_step hν hW ht hs x f (u:ℂ) d he
      intro v hv _
      rw [Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_add]
      apply hz
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add hu (le_mul_of_one_le_left hd.le hv)
  exact go N fun u hu => hr u (((div_le_iff₀ hd).mp hN).trans hu)

theorem rectangle_separating (h : Lower.Surface.Axial hν hV ht) {a b : ℂ}
    {X : H →L[ℂ] H} (hX : X ∈ net (rectangle a b)) (hz : X Ω = 0) :
    X = 0 := by
  apply Cone.Ray.prepared_ext hν hV ht (zero_lt_one : (0:ℝ) < 1)
  intro y _ x hx
  let w := τ (((1:ℝ):ℂ)*Complex.I) y
  rw [zero_apply,inner_zero_right]
  apply return_zero hν hW ht (zero_lt_one : (0:ℝ) < 1) x ((innerSL ℂ w).comp X)
  filter_upwards [annihilate hν hW ht h hX hz hx] with u hu
  let i := ((1:ℝ):ℂ)*Complex.I
  have hi : 0 ≤ i.im := by simp [i]
  change ⟪w,X (tr[(u:ℂ)] (τ i x))⟫ = 0
  have he : tr[(u:ℂ)] (τ i x) = τ i (tr[(u:ℂ)] x) :=
    DFunLike.congr_fun (shift_time hν hW ht (u:ℂ) hi).eq x
  rw [he,hu i hi,inner_zero_right]

theorem separating (h : Lower.Surface.Axial hν hV ht) {D : Set ℂ}
    (hd : Bornology.IsBounded D) {X : H →L[ℂ] H}
    (hX : X ∈ Light.Plane.compactNet hν hV ht D) (hz : X Ω = 0) :
    X = 0 := by
  obtain ⟨a,b,he⟩ := enclose hν hV ht hd
  exact rectangle_separating hν hW ht h (he hX) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect
end
