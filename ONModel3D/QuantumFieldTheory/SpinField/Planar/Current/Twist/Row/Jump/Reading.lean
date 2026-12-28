module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Ingress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Selection

/-! Evaluate the three unnormalized continuations at a single
admissible entrance. The erased clock measures the ordinary row
and the ordinary loss. Only the field continuation restores the
original radius of the ghost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge (response response_nonneg)
open NonGaussian (betaChi)
open Scaling.Thermal Scaling.Thermal.Length
open StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length.Weak (ghost level level_pos reach target reach_finite erase)
open Scaling.Thermal.Length.Weak.Choose (At suffix row)
open scoped ENNReal

variable {β c d ξ H K h f ε : ℝ} {s t L : ℕ}

def units (β : ℝ) (s t : ℕ) :=
  level β s^2 * (box (3*s)).card * (box (3*t)).card * level β t

theorem units_pos (hβ : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < units β s t := by
  have h₀ := level_pos hβ hs
  have h₁ := level_pos hβ ht
  simp only [units,Pressure.box_card]
  positivity

private theorem unit_bound {B R Z U : ℝ}
    (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t)
    (h : (B * level β s^2)^2 ≤ U * (R / (box (3*s)).card) *
      (Z / (((box (3*s)).card:ℝ) * ((box (3*t)).card:ℝ)^2) / level β t^2)) :
    (B * units β s t)^2 ≤ U * R * Z := by
  have h₁ : 0 < ((box (3*s)).card:ℝ) := by rw [Pressure.box_card]; positivity
  have h₂ : 0 < ((box (3*t)).card:ℝ) := by rw [Pressure.box_card]; positivity
  have h₃ := level_pos hβ ht
  exact le_trans (le_of_eq (by unfold units; ring))
    ((mul_le_mul_of_nonneg_right h
      (sq_nonneg (((box (3*s)).card:ℝ) * (box (3*t)).card * level β t))).trans_eq (by field_simp))

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (S : Finset I) (hh : 0 ≤ h)
    (P : Site → I) (p : I → Site) (q : Option I → ℝ)
    {r : Option I → ℝ} {z : Site} {y : I}

structure Reading (β c d ξ H K f : ℝ) (s t L : ℕ) (z : Site) (y : I)
    (r : Option I → ℝ) : Prop where
  traits : Traits G P (r ∘ some) β c d (tile t z) s t y
  labels : TwoLabel (ghost G S hh) r (some ∘ P) (some y) (tile t z) β ξ H z s L t
  field : Source.Field G (r ∘ some) y S (fun i => p i-z ∈ box t)
    (fun i => p i-z ∈ box (3*t)) (level β t) (K * mean G (r ∘ some) P (tile t z) y)
  cap : ∀ i, p i-z ∈ box (3*t) →
    response (ghost G S hh) (Source.table (r ∘ some) (q none)) (some i) none ≤ f

omit [Fintype I] [DecidableEq I] in
theorem physical_target (z : Site) (t : ℕ) :
    target p z t = Source.physical (fun i => p i-z ∈ box t) := by
  funext i
  cases i <;> rfl

omit [Fintype I] in
theorem restore_table (r : Option I → ℝ) :
    Function.update r none (q none) = Source.table (r ∘ some) (q none) := by
  funext i
  cases i <;> simp [Source.table]

variable {a : (Option I → ℝ) → ℝ}

theorem reading_bound (hβ : β ∈ Set.Ioc 0 betaChi)
    (ht : 1 ≤ t) (hs : 6*t ≤ s) (hL : 6 ≤ L)
    (hc : 0 < c) (hd : 0 < d) (hH : 0 ≤ H) (hz : z ∈ box (2*s))
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hn : 2 * ((L:ℝ)+3)^2 * Critical.slidingConstant * X β t ≤ c/8 * X β s)
    (hv : 0 < q none) (hv' : q none ≤ 1) (hp : 0 < f)
    (hf : f ≤ level β t * Real.sqrt (q none))
    (ha : At (ghost G S hh) (erase*q) none (target p z (L*t)) (some y) r)
    (h : a (Function.update r none (q none)) ≤ ε →
      Reading G S hh P p q β c d ξ H K f s t L z y r) :
    let F := suffix (ghost G S hh) q none (fun z => target p z t) a ε z (some y) r
    let R := row (ghost G S hh) (box (3*s)) (some ∘ P) z (some y) r
    let V := debit (ghost G S hh) q none a ε (some ∘ P) s t z (some y) r
    F ≠ ⊤ ∧ R ≠ ⊤ ∧ V ≠ ⊤ ∧
      (F.toReal * units β s t)^2 ≤ multiplier c d ξ H * (K*f)^2 * R.toReal * V.toReal := by
  have hq := ha.entered.nonnegative
  have hr : r none = 0 := by rw [ha.clean]; simp [erase]
  have hR : ∀ i ∈ box (3*s),
      0 ≤ response (ghost G S hh) r (some y) ((some ∘ P) i) := fun _ _ => response_nonneg ..
  have hV : ∀ v ∈ box (3*s),
      0 ≤ loss (ghost G S hh) r (tile t z) (some ∘ P) (some y) ((some ∘ P) v) :=
    fun _ _ => loss_nonneg _ _ _ _ hq _ _
  dsimp only [suffix]
  rw [debit_eq _ _ _ _ _ _ _ _ _ _ hq, Weak.Choose.row,← ENNReal.ofReal_sum_of_nonneg hR]
  by_cases he : a (Function.update r none (q none)) ≤ ε
  · rw [ite_eq_left he,ite_eq_left he,← ENNReal.ofReal_sum_of_nonneg hV,restore_table,physical_target]
    refine ⟨reach_finite _ (Source.table_nonneg (fun i => hq (some i)) hv.le),
      ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top,?_⟩
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg hR),
      ENNReal.toReal_ofReal (Finset.sum_nonneg hV)]
    have he' := h he
    have hb := gain_erased G P hβ hq ht hs hL hc hd hH hz hξ hu hn hh hr
      he'.traits he'.labels he'.field hv hv' hp hf he'.cap
    unfold chargeLoss mean meanLoss at hb
    rw [tile_card] at hb
    exact unit_bound hβ ht hb
  simp [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
