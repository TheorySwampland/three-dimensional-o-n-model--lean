module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common-depth substitution from comparisons of ordinary record
tables. In particular no approximation of conditioned forecasts, of the
calibrated word or of its truncated Taylor evaluation is an input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Asymptotics Filter Finset Real

namespace Table

variable {t : Table} {K ε : ℝ} {m : ℕ}

/-- The total variation errors required for the terminal record and the
unconditioned single-mark and reference-pair records. -/
def Raw (t : Table) (m : ℕ) (K ε : ℝ) : Prop :=
  (∑ x ∈ t.atoms, |t.p x - t.q x * read m (t.density x)|) ≤ ε ∧
    ∀ i ∈ t.legs, ∃ v : Sensor t i, v.Bounded K ∧ v.variation m ≤ ε

theorem Raw.variation (h : t.Raw m K ε) (hK : 0 ≤ K) (hm : ∑ x ∈ t.atoms, t.q x ≤ 1) :
    t.variation m ≤ (t.legs.card + 1 : ℝ) * (1+K) * ε := by
  have he : 0 ≤ ε := (sum_nonneg fun _ _ => abs_nonneg _).trans h.1
  have hi (i) (hi : i ∈ t.legs) :
      ∑ x ∈ t.atoms, t.q x * (t.leg x i).discrepancy m ≤ (1+K) * ε := by
    obtain ⟨v, hb, hv⟩ := h.2 i hi
    exact (v.integrated hK hb hm m).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  simp only [Table.variation, cost, sum_add_distrib, mul_sum]
  rw [sum_comm (s := t.atoms) (t := t.legs)]
  refine (add_le_add (h.1.trans (le_mul_of_one_le_left he
    (le_add_of_nonneg_right hK))) (sum_le_sum hi)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

end Table

variable {ι : Type*} {l : Filter ι} {t : ι → Table} {a F : ι → ℝ} {B C c : ℝ} {D : ℕ}

/-- Hypotheses at a fixed depth D. The only large test is the raw
mark. The single-coefficient moment bound is required one fixed pair of
orders at a time, uniformly over sites in the current word. -/
structure Records (l : Filter ι) (a : ι → ℝ) (t : ι → Table)
    (B C : ℝ) (D : ℕ) (c : ℝ) (F : ι → ℝ) : Prop where
  one : 1 ≤ C
  length : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ B * Meet.window a s
  second : ∀ᶠ s in l, (t s).Second C
  individual : ∀ j d : ℕ, ∀ᶠ s in l, (t s).Individual (√(a s))⁻¹ j d (√(a s))⁻¹
  growth : 0 ≤ c
  mark : ∀ᶠ s in l, 0 ≤ F s ∧ 1 + F s ≤ exp (c * Meet.depth a D s)
  compare : ∀ A : ℕ, ∀ᶠ m in atTop, ∀ᶠ s in l, (t s).Raw m (F s) (a s ^ A)

theorem Records.window (h : Records l a t B C D c F) (ha : Meet.PositiveScale l a) :
    Window l a t B C := by
  refine ⟨h.one, h.length, h.second, individual_moment ha h.length h.individual, ?_⟩
  intro A
  obtain ⟨b, hb⟩ := mark_cost ha h.growth (h.mark.mono fun _ hs => hs.2)
  have hl : ∀ᶠ s in l, ((t s).legs.card + 1 : ℝ) * a s ≤ 1 := by
    filter_upwards [log_cost ha h.length zero_le_one 1, ha.pos,
      ha.zero.eventually_le_const zero_lt_one] with s hs hp hu
    rw [mul_one, pow_one] at hs
    have h₁ := Real.sqrt_pos.mpr hp
    have h₂ : √(a s) ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
    have h₃ : (√(a s))⁻¹ ≤ (a s)⁻¹ := by
      simpa only [inv_pow, Real.sq_sqrt hp.le] using
        le_self_pow₀ ((one_le_inv₀ h₁).mpr h₂) (by decide : (2:ℕ) ≠ 0)
    exact (mul_le_mul_of_nonneg_right (hs.trans h₃) hp.le).trans_eq (inv_mul_cancel₀ hp.ne')
  filter_upwards [h.compare (A+b+1)] with m hm
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hm, h.mark, hl, hb, ha.pos, h.second] with s hv hf hn hk hp h₂
  have hpos : 0 ≤ (t s).variation m := sum_nonneg ((t s).cost_nonneg m)
  rw [Real.norm_of_nonneg hpos]
  refine (hv.variation hf.1 h₂.actual.mass).trans ?_
  have hmul := mul_le_mul hn hk (mul_nonneg (add_nonneg zero_le_one hf.1)
    (pow_nonneg hp.le _)) zero_le_one
  calc
    _ = (((t s).legs.card + 1 : ℝ) * a s) * ((1+F s) * a s^b) * a s^A := by
      rw [pow_succ, pow_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hp.le _) (hmul.trans_eq (one_mul _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ι → E} {w : ι → ℝ} {M : ℕ} {p : ι → FormalMultilinearSeries ℝ E ℝ}

/-- Transfer from common, unconditioned record tables to the moving
word at the stationary letter. The order of choices is D, R, m, then
the filter of actual visits. -/
theorem Records.stationary (h : Records l (Meet.scale y w M) t B C D c F)
    (hy : Meet.Small l y w) (hw : ∀ᶠ s in l, 0 < w s) (hM : 0 < M)
    (hp : ∀ j, ∀ᶠ s in l, Meet.term p j y s = (t s).term j) (R : ℕ) :
    ∀ᶠ m in atTop, (fun s => Meet.jet p m y s - (t s).prediction)
      =O[l] fun s => Meet.scale y w M s ^ R :=
  WordJet.stationary (h.window (hy.positive hw hM)) hy hw hM hp R

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
