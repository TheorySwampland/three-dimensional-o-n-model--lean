module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Sum

/-! The low part of a normalized label along a path and the new high part
created by one digit are both bounded by the remaining normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {T : ℝ} {k p : ℕ}

def Label.growth (P : Label s) : ℕ := ⌈|P.energy|⌉₊+1

theorem input_power (P : Label s) {l n : ℕ} (h : l ≤ n) :
    ((posterior s)^l) (P.input n) = P.input (n-l) := by
  induction l with
  | zero => rw [pow_zero,one_apply_eq_self,Nat.sub_zero]
  | succ l ih =>
    rw [pow_succ',mul_apply_eq_comp,ih (by omega),show n-l = (n-(l+1))+1 by omega]
    exact P.frame.normalized_step _ _

theorem base_one (v : Model Q Δ m A) : 1 < b := one_lt_two.trans v.wide

theorem input_growth (P : Label s) (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ n, amount v M k p (P.input n) ≤ C*(b^P.growth)^n := by
  have hb := base_one v
  have hb₀ := zero_lt_one.trans hb
  obtain ⟨N,C,hC,h⟩ := P.frame.normalized_amount M k p hp P.vector
  obtain ⟨D,hD,hd,_⟩ := forced_sum (inv_nonneg.mpr hb₀.le) zero_lt_one
    (by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hb) N
  refine ⟨C*D,mul_nonneg hC hD,fun n => (h n).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hr : b^P.energy*b ≤ b^P.growth := by
    rw [← Real.rpow_add_one hb₀.ne',← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
    rw [Label.growth]
    push_cast
    exact add_le_add ((le_abs_self _).trans (Nat.le_ceil _)) le_rfl
  have hn := hd n
  rw [mul_one] at hn
  calc
    pathRate m (-P.energy) N n = ((n+1:ℝ)^N*b⁻¹^n)*(b^P.energy*b)^n := by
      rw [pathRate,neg_neg,mul_assoc,← mul_pow,mul_comm b⁻¹,mul_assoc,mul_inv_cancel₀ hb₀.ne',mul_one]
    _ ≤ D*(b^P.growth)^n := mul_le_mul hn (pow_le_pow_left₀ (by positivity) hr n) (by positivity) hD

theorem rep_amount (V : Spectrum s T) (hs : ShiftedTail v) (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ l j : ℕ, 2 ≤ j ∧ ∃ C ≥ (0:ℝ), ∀ x : Test,
      amount v M k p (Product.representative a M x) ≤ C*amount v M l j x := by
  obtain ⟨l,j,hj,C,hC,h⟩ := Product.uniform_power a M V hs k hp
  exact ⟨l,j,hj,C,hC,fun x => by simpa only [pow_zero,one_apply_eq_self] using h 0 x⟩

theorem low_growth (V : Spectrum s T) (hs : ShiftedTail v) (P : Label s) :
    ∃ C ≥ (0:ℝ), ∀ (u : Site) (n l : ℕ), l ≤ n →
      lowSize a M V (Band.Path.walk s u l (P.input n)) ≤ C*(b^P.growth)^(n-l) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := lowSize_shift a M V
  obtain ⟨l,j,hj,D,hD,hd⟩ := rep_amount a M V hs k hp
  obtain ⟨E,hE,he⟩ := input_growth M P l hj
  refine ⟨C*(D*E),by positivity,fun u n t ht => ?_⟩
  refine (h t (P.input n) _ (Digit.Hole.residue_mem m t u)).trans ?_
  rw [input_power P ht,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hd _).trans
    (mul_le_mul_of_nonneg_left (he _) hD)) hC

theorem ready_shift {D : ℕ} {u : Site} {j l : ℕ} (hl : l ≤ j)
    (h : Band.Path.Ready m D u j) : Band.Path.Ready m D (Digit.Hole.ancestor m l u) (j-l) := by
  intro start n hn hD
  rw [← Digit.Hole.ancestor_add]
  exact h (start+l) n (by omega) hD

theorem walk_sub (u : Site) (n : ℕ) (x y : Test) :
    Band.Path.walk s u n (x-y) = Band.Path.walk s u n x - Band.Path.walk s u n y := by
  simp only [Band.Path.walk,map_sub]

theorem above_rep (V : Spectrum s T) {γ : ℝ} {x : Test} (h : V.Above a M γ x) :
    V.Above a M γ (Product.representative a M x) := by
  intro e he i
  exact ((Product.representative_agrees a M x).scalar ((V.dual e).row i)).trans (h e he i)

/-- One level of the high part: propagate the new contribution created at a digit. -/
theorem digit_growth (V : Spectrum s T) (hs : ShiftedTail v) (P : Label s)
    (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ (u : Site) (n l : ℕ), l ≤ n →
      amount v M k p (Product.representative a M
        (V.low (Band.Path.walk s u l (P.input n)))) ≤ C*(b^P.growth)^(n-l) ∧
      amount v M k p (Product.representative a M (posterior s (linear (S (Digit.Hole.digit m l u))
        (V.low (Band.Path.walk s u l (P.input n)))))) ≤ C*(b^P.growth)^(n-l) := by
  obtain ⟨C₀,hC₀,h₀⟩ := low_growth a M V hs P
  obtain ⟨C₁,hC₁,h₁⟩ := low_amount a M V hs k hp
  obtain ⟨l,j,hj,C₂,hC₂,h₂⟩ := Product.uniform_power a M V hs k hp
  obtain ⟨C₃,hC₃,h₃⟩ := low_amount a M V hs (l+1) hj
  let Z := (4*2^l:ℝ)*((m:ℝ)+2)^(l+1)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  refine ⟨C₁*C₀+C₂*(Z*(C₃*C₀)),by positivity,fun u n t ht => ?_⟩
  have hG : 0 ≤ (b^P.growth)^(n-t) := by positivity
  have h := h₀ u n t ht
  let y := V.low (Band.Path.walk s u t (P.input n))
  have hl : amount v M k p (Product.representative a M y) ≤ C₁*C₀*(b^P.growth)^(n-t) :=
    ((h₁ _).trans (mul_le_mul_of_nonneg_left h hC₁)).trans_eq (mul_assoc ..).symm
  have hd : ‖Digit.Hole.digit m t u‖ ≤ (m:ℝ) := mem_box_norm.mp (Digit.Hole.digit_mem m t u)
  have hr : amount v M k p (Product.representative a M (posterior s
      (linear (S (Digit.Hole.digit m t u)) y))) ≤ C₂*(Z*(C₃*C₀))*(b^P.growth)^(n-t) := by
    let z := linear (S (Digit.Hole.digit m t u)) (Product.representative a M y)
    have he := Product.representative_congr a M
      (((Product.representative_agrees a M y).symm.map
        (linear (S (Digit.Hole.digit m t u)))).map (posterior s))
    rw [he]
    have hz := h₂ 1 z
    rw [pow_one] at hz
    refine hz.trans ?_
    rw [mul_assoc C₂]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    refine (Product.shift_amount v M l hj _ _).trans ?_
    rw [mul_assoc Z]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add hd le_rfl) _) (by positivity)) ?_ (amount_nonneg ..) hZ
    exact ((h₃ _).trans (mul_le_mul_of_nonneg_left h hC₃)).trans_eq (mul_assoc ..).symm
  exact ⟨hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hG),
    hr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hG)⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
