module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Cancel
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Coefficient
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The weighted sum of the balanced potential over a region, for a single environment.
The kernel is symmetric, so the sum is taken over the source against the potential
of the region, and the coefficients cancel its average up to the error of the
positive signs outside the zone, continuity/balance.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Geometry (cube mem_cube mean)

variable {N : ℕ+} {β c d₀ C : ℝ} {E : Axes N} {n L R : ℕ} {η : SpinConfiguration N} {g : Site → ℝ}

theorem box_eq_cube (r : ℕ) : box r = cube (fun _ => -(r:ℤ)) (2 * r + 1) := by
  ext x
  rw [Pressure.box_mem_iff, mem_cube]
  refine forall_congr' fun j => ?_
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The total excess of the raised heights over the source. -/
def heightGap (β : ℝ) (E : Axes N) (L R : ℕ) (η : SpinConfiguration N) : ℝ :=
  ∑ i ∈ box (L * R), (Span.raised β (zone L R) (amplitude E.p η) i - height β 0 (amplitude E.p η) i)

/-- The total defect of the raised weights over the source. -/
def costGap (β : ℝ) (E : Axes N) (n L R : ℕ) (η : SpinConfiguration N) : ℝ :=
  ∑ i ∈ box (L * R), (Span.cost β E n i η - Span.raisedCost β E n (zone L R) i η)

theorem heightGap_nonneg (hβ : 0 ≤ β) (E : Axes N) (L R : ℕ) (η : SpinConfiguration N) :
    0 ≤ heightGap β E L R η := Finset.sum_nonneg fun i _ =>
  sub_nonneg.mpr (Span.height_le_raised hβ (amplitude_nonneg' _ _) _ i)

/-- The weighted sum over a region P in terms of the potential of P. -/
theorem region_sum (hβ : 0 ≤ β) (P : Finset Site) : ∑ x ∈ P, height β 0 (amplitude E.p η) x *
      balanced β E n c d₀ L R g x η = ∑ y ∈ box (L * R), height β 0 (amplitude E.p η) y *
        (lead β E n c d₀ L R η * g y - offset β E n c d₀ L R g η) * bulk β E R P 1 y η := by
  have h1 := exchange hβ E R P (box (L * R)) 1 g η
  have h2 := exchange hβ E R P (box (L * R)) 1 1 η
  simp only [Pi.one_apply, one_mul] at h1 h2
  have e : ∑ x ∈ P, height β 0 (amplitude E.p η) x * balanced β E n c d₀ L R g x η =
      lead β E n c d₀ L R η * ∑ x ∈ P, height β 0 (amplitude E.p η) x *
        bulk β E R (box (L * R)) g x η - offset β E n c d₀ L R g η *
          ∑ x ∈ P, height β 0 (amplitude E.p η) x * bulk β E R (box (L * R)) 1 x η := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [balanced]
    ring
  rw [e, h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The coefficients cancel the raised heights exactly. -/
theorem raised_cancel (g : Site → ℝ) (hc : 0 < c) (hd : 0 < d₀) (hR : 1 ≤ R) :
    ∑ y ∈ box (L * R), Span.raised β (zone L R) (amplitude E.p η) y *
      (lead β E n c d₀ L R η * g y - offset β E n c d₀ L R g η) = 0 := by
  have hR0 : (R:ℝ) ^ 3 ≠ 0 := by positivity
  have h1 : ∑ y ∈ box (L * R), g y * Span.raised β (zone L R) (amplitude E.p η) y =
      mass β E L R g η * (R:ℝ) ^ 3 := (div_mul_cancel₀ _ hR0).symm
  have h2 : ∑ y ∈ box (L * R), (1 : Site → ℝ) y * Span.raised β (zone L R) (amplitude E.p η) y =
      mass β E L R 1 η * (R:ℝ) ^ 3 := (div_mul_cancel₀ _ hR0).symm
  have e : ∑ y ∈ box (L * R), Span.raised β (zone L R) (amplitude E.p η) y *
      (lead β E n c d₀ L R η * g y - offset β E n c d₀ L R g η) =
        lead β E n c d₀ L R η * (mass β E L R g η * (R:ℝ) ^ 3) -
          offset β E n c d₀ L R g η * (mass β E L R 1 η * (R:ℝ) ^ 3) := by
    rw [← h1, ← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.one_apply]
    ring
  rw [e]
  by_cases h : lead β E n c d₀ L R η = 0
  · rw [offset, h]
    ring
  · have h3 : mass β E L R 1 η ≠ 0 := (hc.trans_le (of_gate_ne_zero hc hd h).1).ne'
    rw [offset]
    field_simp
    ring

theorem abs_single_le (j k : Fin 3) : |(Pi.single k 1 : Site) j| ≤ 1 := by
  by_cases h : j = k
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- The first bonds at the two ends of a bond are near. -/
theorem near_self (f : LatticeBond) :
    ((target f, 0) : LatticeBond) ∈ Span.near f.1 ∧ ((f.1, 0) : LatticeBond) ∈ Span.near f.1 := by
  have h (k : Fin 3) (j : Fin 3) := abs_le.mp (abs_single_le j k)
  constructor <;> rw [Span.mem_near_iff] <;> constructor <;> intro j <;> have h1 := h f.2 j <;>
    have h2 := h 0 j <;> simp only [target, Pi.add_apply] <;> rw [abs_le] <;> constructor <;>
      linarith [h1.1, h1.2, h2.1, h2.2]

/-- The square of the weighted sum over a region. -/
theorem region_sq_le (hβ : 0 ≤ β) (hC : 0 ≤ C) (hc : 0 < c) (hd : 0 < d₀) (hR : 1 ≤ R)
    (hg : ∀ x, |g x| ≤ 1)
    (h1 : ∀ (u : Site → ℝ) (i : Site) (k : Fin 3), (height β 0 (amplitude E.p η) i ^ 2 +
      height β 0 (amplitude E.q η) i ^ 2) * (u i - u (Span.agent β E n (i, k) η)) ^ 2 ≤
        C * Span.cost β E n i η * Span.energyAt β E n i u η)
    (h2 : ∀ (u : Site → ℝ) (i : Site), ∀ e ∈ Span.near i, ∀ f ∈ Span.near i,
      (u (Span.agent β E n e η) - u (Span.agent β E n f η)) ^ 2 ≤
        C * Span.cost β E n i η * Span.energyAt β E n i u η)
    (h3 : ∀ (u : Site → ℝ) (i : Site), 0 ≤ Span.energyAt β E n i u η)
    (hX : 0 ≤ costGap β E n L R η)
    {P : Finset Site} (hP : (P.card : ℝ) ≤ (R:ℝ) ^ 3) :
    (∑ x ∈ P, height β 0 (amplitude E.p η) x * balanced β E n c d₀ L R g x η) ^ 2 ≤
      800 * C * (2 * (L * R) + 1) ^ 2 * ((2 * d₀ * (R:ℝ) ^ 3 + costGap β E n L R η) *
        ∑ i ∈ box (L * R), Span.energyAt β E n i (fun y => bulk β E R P 1 y η) η) +
          8 * ((R:ℝ) * heightGap β E L R η) ^ 2 := by
  let Q := box (L * R)
  let x (y : Site) := height β 0 (amplitude E.p η) y
  let u (y : Site) := bulk β E R P 1 y η
  let w (y : Site) := lead β E n c d₀ L R η * g y - offset β E n c d₀ L R g η
  let D (i : Site) := Span.cost β E n i η
  let e (i : Site) := Span.energyAt β E n i u η
  let q (i : Site) := u (Span.agent β E n (i, 0) η)
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hD (i) : 0 ≤ D i := zero_le_one.trans (Span.one_le_cost hβ E n i η)
  have hY := heightGap_nonneg hβ E L R η
  rw [region_sum hβ P]
  change (∑ y ∈ Q, x y * w y * u y) ^ 2 ≤ _
  by_cases h0 : lead β E n c d₀ L R η = 0
  · have hw0 (y) : w y = 0 := by
      simp only [w, offset, h0, zero_mul, sub_zero]
    simp only [hw0, mul_zero, zero_mul, Finset.sum_const_zero]
    have h4 : 0 ≤ ∑ i ∈ Q, e i := Finset.sum_nonneg fun i _ => h3 u i
    change (0:ℝ) ^ 2 ≤ 800 * C * (2 * (L * R) + 1) ^ 2 * ((2 * d₀ * (R:ℝ) ^ 3 + costGap β E n L R η) *
      ∑ i ∈ Q, e i) + _
    rw [zero_pow two_ne_zero]
    positivity
  have hload := (of_gate_ne_zero hc hd h0).2
  have hw (y) : |w y| ≤ 2 := by
    have a1 := lead_mem β E n c d₀ L R η
    have a2 := abs_offset_le hβ E n c d₀ L R hg η
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg a1.1]
    have a3 : lead β E n c d₀ L R η * |g y| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) a1.2).trans (hg y)
    linarith
  have hu (y) : |u y| ≤ R := by
    refine (abs_bulk_le hβ E R P 1 y η).trans ?_
    simp only [Pi.one_apply, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [div_le_iff₀ (by positivity)]
    exact hP.trans_eq (by ring)
  have key := cancel_mean_sq_le (a := fun _ => -((L * R : ℕ):ℤ)) (m := 2 * (L * R) + 1) (x := x)
    (w := w) (u := u) (q := q) (D := D) (e := e) (by omega) hC hD (fun i => h3 u i)
    (fun i => height_mem hβ E η i) hw (fun i => ?_) (fun f => ?_)
  · rw [← box_eq_cube] at key
    push_cast at key
    let S := ∑ y ∈ Q, x y * w y
    let μ := mean Q q
    have hμ : |μ| ≤ R := by
      have hcard : (0:ℝ) < Q.card := by
        rw [Pressure.box_card]
        positivity
      change |(∑ y ∈ Q, q y) / Q.card| ≤ R
      rw [abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (R:ℝ)
        fun y _ => hu _).trans_eq ?_)
      rw [nsmul_eq_mul, mul_comm]
    have hS : |S| ≤ 2 * heightGap β E L R η := by
      have h4 := raised_cancel (β := β) (E := E) (n := n) (L := L) (η := η) g hc hd hR
      have h5 : S = -∑ y ∈ Q, (Span.raised β (zone L R) (amplitude E.p η) y - x y) * w y := by
        have h6 : ∑ y ∈ Q, (Span.raised β (zone L R) (amplitude E.p η) y - x y) * w y =
            ∑ y ∈ Q, Span.raised β (zone L R) (amplitude E.p η) y * w y - S := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [h6, h4]
        ring
      rw [h5, abs_neg, heightGap, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      have h7 : 0 ≤ Span.raised β (zone L R) (amplitude E.p η) y - x y :=
        sub_nonneg.mpr (Span.height_le_raised hβ (amplitude_nonneg' _ _) _ y)
      rw [abs_mul, abs_of_nonneg h7, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw y) h7
    have hcost : ∑ i ∈ Q, D i ≤ 2 * d₀ * (R:ℝ) ^ 3 + costGap β E n L R η := by
      have h4 : ∑ i ∈ Q, D i = load β E n L R η * (R:ℝ) ^ 3 + costGap β E n L R η := by
        rw [load, div_mul_cancel₀ _ (by positivity), costGap, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h4]
      exact add_le_add (mul_le_mul_of_nonneg_right hload (by positivity)) le_rfl
    have he : 0 ≤ ∑ i ∈ Q, e i := Finset.sum_nonneg fun i _ => h3 u i
    have b1 : (μ * S) ^ 2 ≤ (2 * ((R:ℝ) * heightGap β E L R η)) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> have h8 := abs_le.mp ((abs_mul μ S).trans_le
        (mul_le_mul hμ hS (abs_nonneg _) hR0.le)) <;> linarith [h8.1, h8.2]
    have b2 : (∑ y ∈ Q, x y * w y * u y) ^ 2 ≤
        2 * (∑ y ∈ Q, x y * w y * u y - μ * S) ^ 2 + 2 * (μ * S) ^ 2 := by
      nlinarith [sq_nonneg (∑ y ∈ Q, x y * w y * u y - 2 * (μ * S))]
    have b3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost he)
      (by positivity : (0:ℝ) ≤ 400 * C * (2 * (L * R) + 1) ^ 2)
    have b4 : (∑ y ∈ Q, x y * w y * u y - μ * S) ^ 2 ≤
        400 * C * (2 * (L * R) + 1) ^ 2 * ((∑ i ∈ Q, D i) * ∑ i ∈ Q, e i) := key
    change _ ≤ 800 * C * (2 * (L * R) + 1) ^ 2 * ((2 * d₀ * (R:ℝ) ^ 3 + costGap β E n L R η) *
      ∑ i ∈ Q, e i) + _
    linarith
  · have h4 := h1 u i 0
    have h5 : x i ^ 2 * (u i - q i) ^ 2 ≤ (x i ^ 2 + height β 0 (amplitude E.q η) i ^ 2) *
        (u i - q i) ^ 2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    exact h5.trans (h4.trans_eq (by ring))
  · refine (h2 u f.1 (target f, 0) ?_ (f.1, 0) ?_).trans_eq (by ring)
    · exact (near_self f).1
    · exact (near_self f).2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
