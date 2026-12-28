module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Exceptional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Transfer
public import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite terminal records for one word. The extra index in the product
is the relative density of the full terminal record. The other factors
are forecasts at individual rings, not raw marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries

/-- The two true terminal laws and their single-ring forecasts, with
the original displacement already inserted in the graded coefficients. -/
structure Table where
  Ω : Type
  I : Type
  atoms : Finset Ω
  legs : Finset I
  p : Ω → ℝ
  q : Ω → ℝ
  density : Ω → PowerSeries ℝ
  leg : Ω → I → Leg
  p_nonneg : ∀ x ∈ atoms, 0 ≤ p x
  q_nonneg : ∀ x ∈ atoms, 0 ≤ q x
  normalized : ∀ x ∈ atoms, coeff 0 (density x) = 1

namespace Table

variable (t : Table) {C r δ : ℝ} {m : ℕ}

/-- The unexpanded stationary word at a terminal atom. -/
def target (x : t.Ω) : ℝ := ∏ i ∈ t.legs, (t.leg x i).F

def prediction : ℝ := ∑ x ∈ t.atoms, t.p x * t.target x

/-- A single total-degree coefficient, averaged after multiplication. -/
def term (d : ℕ) : ℝ :=
  ∑ x ∈ t.atoms, t.q x * coeff d (t.density x * ∏ i ∈ t.legs, (t.leg x i).f)

def source (x : t.Ω) (i : Option t.I) : PowerSeries ℝ :=
  i.elim (t.density x) fun j => (t.leg x j).f

def other (x : t.Ω) (i : Option t.I) : ℝ :=
  i.elim (t.p x / t.q x) fun j => (t.leg x j).F

def baseline (x : t.Ω) : Option t.I → ℝ :=
  Option.elim' 1 fun i => |coeff 0 (t.leg x i).f|

theorem term_sum (m : ℕ) :
    ∑ d ∈ range (m+1), t.term d =
      ∑ x ∈ t.atoms, t.q x * read m (∏ i ∈ t.legs.insertNone, t.source x i) := by
  unfold term
  rw [sum_comm]
  simp only [prod_insertNone, read, mul_sum, source, Option.elim]

theorem change (x : t.Ω) (hx : 0 < t.q x) :
    t.p x * t.target x = t.q x * ∏ i ∈ t.legs.insertNone, t.other x i := by
  rw [prod_insertNone, ← mul_assoc]
  simp only [other, Option.elim, mul_div_cancel₀ _ hx.ne', target]

theorem baseline_eq (x : t.Ω) (hx : x ∈ t.atoms) (i : Option t.I) :
    realNorm (coeff 0 (t.source x i)) = t.baseline x i := by
  cases i with
  | none =>
    simp only [source, Option.elim, t.normalized x hx, realNorm_eq, abs_one]
    rfl
  | some i => exact realNorm_eq _

theorem subword (hc : 1 ≤ C)
    (h : Subword t.atoms t.q t.legs (fun x i => |coeff 0 (t.leg x i).f|) C) :
    Subword t.atoms t.q t.legs.insertNone t.baseline C := by
  intro u hu
  have hu' : u.eraseNone ⊆ t.legs :=
    fun _ h => some_mem_insertNone.mp (hu (mem_eraseNone.mp h))
  have h₁ := h _ hu'
  simp only [prod_eraseNone] at h₁
  exact h₁.trans (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hc) _)
    (pow_le_pow_right₀ hc (card_eraseNone_le u)) _)

/-- A sum of individual finite norms, measured before the large dilation
is removed. Its moments require only single-leg and density moments. -/
def size (m : ℕ) (r : ℝ) (x : t.Ω) : ℝ :=
  1 + radius realNorm m (r^2) (t.density x) + ∑ i ∈ t.legs, (t.leg x i).size m r

theorem one_le_size (m : ℕ) (r : ℝ) (x : t.Ω) : 1 ≤ t.size m r x :=
  (le_add_of_nonneg_right (apply_nonneg _ _)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => Leg.size_nonneg _ _ _))

theorem leg_size (m : ℕ) (r : ℝ) (x : t.Ω) {i : t.I} (hi : i ∈ t.legs) :
    (t.leg x i).size m r ≤ t.size m r x :=
  (single_le_sum (f := fun j => (t.leg x j).size m r)
    (fun _ _ => Leg.size_nonneg _ _ _) hi).trans
    (le_add_of_nonneg_left (add_nonneg zero_le_one (apply_nonneg _ _)))

theorem density_size (m : ℕ) (r : ℝ) (x : t.Ω) :
    radius realNorm m (r^2) (t.density x) ≤ t.size m r x :=
  (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => Leg.size_nonneg _ _ _))

theorem positive (hr : 1 ≤ r) (m : ℕ) (x : t.Ω) (i : Option t.I) (hi : i ∈ t.legs.insertNone) :
    (∑ d ∈ range m, realNorm (coeff (d+1) (t.source x i))) ≤ t.size m r x := by
  refine (positive_sum _ (one_le_pow₀ (n := 2) hr) _ _).trans ?_
  cases i with
  | none => exact t.density_size _ _ _
  | some i => exact Leg.size_f (t.leg_size _ _ _ (some_mem_insertNone.mp hi))

/-- The first term is the absolute error for the whole terminal record.
The other terms are discrepancies of the marginal, the marked numerator
and the two-point reference on each local record. -/
def cost (m : ℕ) (x : t.Ω) : ℝ :=
  |t.p x - t.q x * read m (t.density x)| +
    t.q x * ∑ i ∈ t.legs, (t.leg x i).discrepancy m

def variation (m : ℕ) : ℝ := ∑ x ∈ t.atoms, t.cost m x

def moment (m : ℕ) (r : ℝ) (d : ℕ) : ℝ := ∑ x ∈ t.atoms, t.q x * t.size m r x ^ d

theorem cost_nonneg (m : ℕ) (x : t.Ω) (hx : x ∈ t.atoms) : 0 ≤ t.cost m x :=
  add_nonneg (abs_nonneg _) (mul_nonneg (t.q_nonneg x hx)
    (sum_nonneg fun _ _ => Leg.discrepancy_nonneg _ _))

theorem cover (hr : 1 ≤ r) (m : ℕ) {d : ℕ} (hd : 0 < d) (x : t.Ω) (hx : x ∈ t.atoms) :
    t.p x ≤ 2 * t.q x + (t.cost m x + t.q x * (t.size m r x / r)^d) := by
  have h := read_center hr (t.density_size m r x)
  rw [t.normalized x hx] at h
  have hq := t.q_nonneg x hx
  refine (cover_mass hq h hd).trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
  exact le_add_of_nonneg_right (mul_nonneg hq (sum_nonneg fun _ _ => Leg.discrepancy_nonneg _ _))

/-- The same good event is used for all legs and for the joint density. -/
theorem good (hr : 1 ≤ r) (hδ : (r⁻¹)^(m+1) ≤ δ) (hδ' : δ ≤ 1/16)
    (x : t.Ω) (hx : x ∈ t.atoms) (hq : 0 < t.q x)
    (he : t.cost m x ≤ δ * t.q x) (ha : t.size m r x ≤ r) :
    ∀ i ∈ t.legs.insertNone,
      radius realNorm m r (t.source x i) ≤ t.baseline x i + 1 ∧
      realNorm (t.other x i - read m (t.source x i)) ≤ 84 * δ * r := by
  have hd := (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hr)) _).trans hδ
  unfold cost at he
  rw [forall_mem_insertNone]
  constructor
  · have h₁ := radius_center hr (t.density_size m r x)
    rw [t.normalized x hx, abs_one] at h₁
    refine ⟨h₁.trans (add_le_add le_rfl ((div_le_one (zero_lt_one.trans_le hr)).mpr ha)), ?_⟩
    change realNorm (t.p x / t.q x - read m (t.density x)) ≤ _
    rw [realNorm_eq, div_sub' hq.ne', abs_div, abs_of_pos hq]
    refine le_trans ((div_le_iff₀ hq).mpr ?_) (show δ ≤ 84 * δ * r by
      exact (by linarith only [hd] : δ ≤ 84 * δ).trans
        (le_mul_of_one_le_right (by positivity) hr))
    exact (le_add_of_nonneg_right (mul_nonneg hq.le
      (sum_nonneg fun _ _ => Leg.discrepancy_nonneg _ _))).trans he
  · intro i hi
    have hleg := (t.leg_size m r x hi).trans ha
    have herr : (t.leg x i).discrepancy m ≤ δ := by
      refine (single_le_sum (f := fun j => (t.leg x j).discrepancy m)
        (fun _ _ => Leg.discrepancy_nonneg _ _) hi).trans ?_
      apply le_of_mul_le_mul_left _ hq
      rw [mul_comm _ δ]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans he
    exact ⟨(Leg.regular hr hleg).2.2.1,
      (realNorm_eq _).trans_le (Leg.compare hr hδ hδ' hleg herr)⟩

end Table
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
