module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Definition

/-! # Concentric intervals for the two parts of the panel

There is one family at the scale of one block width and one at
twice that scale. Their middle thirds control the selected cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


open Scaling.Equator.Window.Ramp.Shell

namespace Band

variable {n : ℕ}

def margin (n : ℕ) : ℝ := 1 / (10 * ((n:ℝ)+1))

def start (i : Fin n) : ℝ := 1 + margin n + 2 * i.val * margin n

def stop (i : Fin n) : ℝ := start i + margin n

theorem margin_pos (n : ℕ) : 0 < margin n := by
  unfold margin
  positivity

theorem stop_le (i : Fin n) : stop i + margin n ≤ (13:ℝ)/10 := by
  have he : (10 * ((n:ℝ)+1)) * margin n = 1 := by
    unfold margin
    field_simp
  have hl : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  unfold stop start
  linarith only [he,margin_pos n,mul_lt_mul_of_pos_right hl (margin_pos n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (margin_pos n).le]

theorem layout (n : ℕ) : Layout (margin n) (@start n) (@stop n) := by
  refine ⟨fun i => le_add_of_nonneg_right ?_,fun _ => le_rfl,
    fun i => (stop_le i).trans (by norm_num),?_⟩
  · exact mul_nonneg (by positivity) (margin_pos n).le
  intro i j hij
  have hl : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  unfold stop start
  linarith only [margin_pos n,mul_le_mul_of_nonneg_right hl (margin_pos n).le]

def unit (e : Bool) : ℕ := if e then 2 else 1

theorem unit_eq (e : Bool) : unit e = 1 ∨ unit e = 2 := by cases e <;> simp [unit]

abbrev main (y : Site) (B : ℕ) (e : Bool) (i : Fin n) (x : Site) : Prop :=
  InBand y (unit e * B) (start i) (stop i) x

abbrev mid (y : Site) (B : ℕ) (e : Bool) (i : Fin n) (x : Site) : Prop :=
  Middle y (unit e * B) (start i) (stop i) x

variable {y x z : Site} {B : ℕ} {e f : Bool} {i k : Fin n}

theorem unit_le (e : Bool) (B : ℕ) : (B : ℝ) ≤ ↑(unit e * B) := by
  rcases unit_eq e with h|h <;> rw [h] <;> norm_num
  linarith [Nat.cast_nonneg (α := ℝ) B]

theorem unit_upper (e : Bool) (B : ℕ) : (↑(unit e * B) : ℝ) ≤ 2 * B := by
  rcases unit_eq e with h|h <;> rw [h] <;> norm_num
  linarith [Nat.cast_nonneg (α := ℝ) B]

theorem main_bounds (hx : main y B e i x) :
    ↑(unit e * B) < ‖x-y‖ ∧ ‖x-y‖ ≤ (13:ℝ)/10 * ↑(unit e * B) := by
  have h₁ : 1 ≤ start i := by linarith [(layout n).first i,margin_pos n]
  have h₂ : stop i ≤ (13:ℝ)/10 := by linarith [stop_le i,margin_pos n]
  have hp : (0:ℝ) ≤ ↑(unit e * B) := Nat.cast_nonneg _
  exact ⟨lt_of_le_of_lt ((one_mul (↑(unit e * B) : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_right h₁ hp)) hx.1,
    hx.2.trans (mul_le_mul_of_nonneg_right h₂ hp)⟩

theorem near_main (hx : mid y B e i x) (hz : ‖z-x‖ ≤ margin n * B / 3) :
    main y B e i z := by
  have hlo := norm_sub_le_norm_sub_add_norm_sub x z y
  have hup := norm_sub_le_norm_sub_add_norm_sub z x y
  rw [norm_sub_rev x z] at hlo
  have hδ := mul_le_mul_of_nonneg_left (unit_le e B) (margin_pos n).le
  unfold mid Middle InBand stop at hx
  unfold main InBand stop
  constructor <;> linarith only [hlo,hup,hz,hδ,hx.1,hx.2]

theorem mid_main (hx : mid y B e i x) : main y B e i x :=
  near_main hx (by rw [sub_self,norm_zero]; have := margin_pos n; positivity)

theorem mid_ball {c v : Site} {L : ℕ}
    (hx : mid (center c L v) (width L) e i x) : x ∈ ball c L v 3 := by
  rw [ball,mem_move_box,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [(main_bounds (mid_main hx)).2,unit_upper e (width L),Nat.cast_nonneg (α := ℝ) L,
    Nat.cast_nonneg (α := ℝ) (width L)]

theorem unique (hx : main y B e i x) (hx' : main y B f k x) : e = f ∧ i = k := by
  have h₁ := main_bounds hx
  have h₂ := main_bounds hx'
  have he : e = f := by
    cases e <;> cases f
    · rfl
    · norm_num [unit] at h₁ h₂
      linarith [Nat.cast_nonneg (α := ℝ) B]
    · norm_num [unit] at h₁ h₂
      linarith [Nat.cast_nonneg (α := ℝ) B]
    · rfl

  subst f
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy i k with h | h | h
  · exact (hx'.1.not_ge (hx.2.trans (mul_le_mul_of_nonneg_right
      ((layout n).order _ _ h) (Nat.cast_nonneg _)))).elim
  · exact h
  exact (hx.1.not_ge (hx'.2.trans (mul_le_mul_of_nonneg_right
    ((layout n).order _ _ h) (Nat.cast_nonneg _)))).elim

theorem exists_mid (y : Site) (hB : 3 ≤ margin n * B) (e : Bool) (i : Fin n) :
    ∃ x : Site, mid y B e i x := by
  let a := ((2 * start i + stop i) / 3) * ↑(unit e * B)
  have hs : 0 ≤ start i := by linarith [(layout n).first i,margin_pos n]
  have hp : 0 ≤ a := by unfold a stop; have := margin_pos n; positivity
  have hu := mul_le_mul_of_nonneg_left (unit_le e B) (margin_pos n).le
  refine ⟨y + Pi.single 0 ((⌊a⌋₊+1:ℕ) : ℤ),?_⟩
  unfold mid Middle InBand
  rw [add_sub_cancel_left,Pi.norm_single,Int.norm_natCast,Nat.cast_add,Nat.cast_one]
  refine ⟨Nat.lt_floor_add_one a,?_⟩
  have ht := Nat.floor_le hp
  unfold a at ht ⊢
  unfold stop at ht ⊢
  linarith only [ht,hB,hu]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
