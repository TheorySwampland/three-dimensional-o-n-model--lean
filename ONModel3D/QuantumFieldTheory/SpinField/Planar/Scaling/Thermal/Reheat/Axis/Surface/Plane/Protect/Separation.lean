module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Reach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An operator annihilating the vacuum on a bounded window vanishes
if short time translates of distant rectangles commute with it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Light.Plane (nested nested_le rectangle mem_rectangle)
open Ultra (operators)
open scoped ComplexInnerProductSpace

variable (χ : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert χ (nested_le U hW) ht
local notation "J" => toWhole χ hW ht
local notation "τ" => time χ (nested_le U hW) ht
local notation "Ω" => origin χ (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

open Cone.Physical (shift shift_time shift_origin shift_zero shift_add away move_ball)
local notation "net" => localNet χ hV ht
local notation "tr[" u "]" => shift χ hW ht u
local notation "nullOn" => Kills χ hV ht

open Cone.Physical (read_step)

theorem annihilate (h : Axial χ hV ht) {a b : ℂ}
    {X : H →L[ℂ] H} (hX : X ∈ net (rectangle a b)) (hz : X Ω = 0)
    {x : H} (hx : Prepared χ hV ht x) :
    ∀ᶠ u : ℝ in atTop, nullOn X (tr[(u:ℂ)] x) := by
  induction hx with
  | vacuum =>
    refine .of_forall fun u => ?_
    rw [shift_origin]
    exact kills_origin χ hV ht hz
  | @delay x _ s hs ih =>
    have hs' : 0 ≤ ((s:ℂ)*Complex.I).im := by simpa using hs.le
    filter_upwards [ih] with u hu
    rw [show tr[(u:ℂ)] (τ ((s:ℂ)*Complex.I) x) = τ ((s:ℂ)*Complex.I) (tr[(u:ℂ)] x) from
      DFunLike.congr_fun (shift_time χ hW ht (u:ℂ) hs').eq _]
    exact delay χ hV ht hu hs'

  | @insert x _ s hs P Y hP hY ih =>
    have hs' : 0 ≤ ((s:ℂ)*Complex.I).im := by simpa using hs.le
    filter_upwards [ih,away χ hW ht hP hY b.re] with u hu hy
    obtain ⟨c,d,hbc,hy⟩ := hy
    obtain ⟨δ,hδ,hc⟩ := h a b c d hbc
    let Z := observe χ hV ht Y
    have hk := insert χ hV ht hu hδ _ (fun v hv => hc v hv X hX _ hy)
    have he : (tr[(u:ℂ)] * Z * tr[-(u:ℂ)]) (tr[(u:ℂ)] x) = tr[(u:ℂ)] (Z x) := by
      change ((tr[(u:ℂ)] * Z * tr[-(u:ℂ)]) * tr[(u:ℂ)]) x = _
      rw [mul_assoc,← shift_add,neg_add_cancel,shift_zero,mul_one]
      rfl
    rw [he] at hk
    rw [show tr[(u:ℂ)] (τ ((s:ℂ)*Complex.I) (Z x)) =
        τ ((s:ℂ)*Complex.I) (tr[(u:ℂ)] (Z x)) from
      DFunLike.congr_fun (shift_time χ hW ht (u:ℂ) hs').eq _]
    exact delay χ hV ht hk hs'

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
      apply read_step χ hW ht hs x f (u:ℂ) d he
      intro v hv _
      rw [Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_add]
      apply hz
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add hu (le_mul_of_one_le_left hd.le hv)
  exact go N fun u hu => hr u (((div_le_iff₀ hd).mp hN).trans hu)

theorem rectangle_separating (h : Axial χ hV ht) {a b : ℂ}
    {X : H →L[ℂ] H} (hX : X ∈ net (rectangle a b)) (hz : X Ω = 0) :
    X = 0 := by
  apply Cone.Ray.prepared_ext χ hV ht (zero_lt_one : (0:ℝ) < 1)
  intro y _ x hx
  let w := τ (((1:ℝ):ℂ)*Complex.I) y
  rw [zero_apply,inner_zero_right]
  apply return_zero χ hW ht (zero_lt_one : (0:ℝ) < 1) x ((innerSL ℂ w).comp X)
  filter_upwards [annihilate χ hW ht h hX hz hx] with u hu
  let i := ((1:ℝ):ℂ)*Complex.I
  have hi : 0 ≤ i.im := by simp [i]
  change ⟪w,X (tr[(u:ℂ)] (τ i x))⟫ = 0
  have he : tr[(u:ℂ)] (τ i x) = τ i (tr[(u:ℂ)] x) :=
    DFunLike.congr_fun (shift_time χ hW ht (u:ℂ) hi).eq x
  rw [he,hu i hi,inner_zero_right]

theorem separating (h : Axial χ hV ht) {D : Set ℂ}
    (hd : Bornology.IsBounded D) {X : H →L[ℂ] H}
    (hX : X ∈ compactNet χ hV ht D) (hz : X Ω = 0) :
    X = 0 := by
  obtain ⟨a,b,he⟩ := enclose χ hV ht hd
  exact rectangle_separating χ hW ht h (he hX) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect
end
