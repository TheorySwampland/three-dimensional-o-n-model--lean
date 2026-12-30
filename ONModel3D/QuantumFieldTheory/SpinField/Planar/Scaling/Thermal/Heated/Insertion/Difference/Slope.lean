module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A function of one real variable is differentiable to a given order when
its mixed differences are bounded by the products of the steps. The
derivative inherits the bounds with one order less. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Filter Set
open scoped Topology

/-- The mixed difference with a list of steps. -/
def mixed : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [],g,x => g x
  | η::l,g,x => mixed l g (x+η) - mixed l g x

theorem mixed_append (l : List ℝ) (ζ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    mixed (l ++ [ζ]) g x = mixed l (fun y => g (y+ζ) - g y) x := by
  induction l generalizing x with
  | nil => rfl
  | cons η l ih => rw [List.cons_append,mixed,ih,ih,mixed]

theorem mixed_const_mul (l : List ℝ) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    mixed l (fun y => c * g y) x = c * mixed l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons η l ih => rw [mixed,ih,ih,mixed,mul_sub]

/-- Bounds of all mixed differences up to the order K inside an interval. -/
def Slopes (a b : ℝ) (K : ℕ) (C : ℕ → ℝ) (ζ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ l : List ℝ, l.length ≤ K → (∀ η ∈ l, 0 < η ∧ η ≤ ζ) → ∀ x, a < x → x + l.sum < b →
    |mixed l g x| ≤ C l.length * l.prod

variable {a b ζ : ℝ} {K : ℕ} {C : ℕ → ℝ} {g : ℝ → ℝ}

private theorem sum_nonneg {l : List ℝ} (h : ∀ η ∈ l, 0 < η ∧ η ≤ ζ) : 0 ≤ l.sum :=
  List.sum_nonneg fun η hη => (h η hη).1.le

theorem mixed_tendsto {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : ∀ x, a < x → x < b →
    Tendsto (fun n => f n x) atTop (𝓝 (g x))) (l : List ℝ) (hl : ∀ η ∈ l, 0 < η ∧ η ≤ ζ)
    {x : ℝ} (hx : a < x) (hx' : x + l.sum < b) :
    Tendsto (fun n => mixed l (f n) x) atTop (𝓝 (mixed l g x)) := by
  induction l generalizing x with
  | nil => exact h x hx (by simpa using hx')
  | cons η l ih =>
    have hη := (hl η List.mem_cons_self).1
    have hl' : ∀ η ∈ l, 0 < η ∧ η ≤ ζ := fun η h => hl η (List.mem_cons_of_mem _ h)
    rw [List.sum_cons] at hx'
    exact (ih hl' (by linarith only [hx,hη]) (by linarith only [hx'])).sub
      (ih hl' hx (by linarith only [hx',hη]))

/-- The difference quotient. -/
def quotient (g : ℝ → ℝ) (δ x : ℝ) : ℝ := δ⁻¹ * (g (x+δ) - g x)

section Derivative

variable (hs : Slopes a b (K+2) C ζ g)
include hs

private theorem first {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ ζ) (hx : a < x) (hx' : x + δ < b) :
    |g (x+δ) - g x| ≤ C 1 * δ := by
  have h := hs [δ] (by simp) (by simpa using ⟨hδ,hδ'⟩) x hx (by simpa using hx')
  simpa [mixed] using h

theorem second {δ η x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ ζ) (hη : 0 < η) (hη' : η ≤ ζ)
    (hx : a < x) (hx' : x + η + δ < b) :
    |(g (x+η+δ) - g (x+η)) - (g (x+δ) - g x)| ≤ C 2 * (η*δ) := by
  have h := hs [η,δ] (by simp) (by simpa using ⟨⟨hη,hη'⟩,hδ,hδ'⟩) x hx (by
    simpa [add_assoc] using hx')
  simpa [mixed] using h

/-- A long step against many short ones. -/
private theorem multiple {δ x : ℝ} (hδ : 0 < δ) (hx : a < x) (n : ℕ) (hn : (n:ℝ)*δ ≤ ζ)
    (hx' : x + n*δ + δ < b) :
    |(g (x+n*δ) - g x) - n * (g (x+δ) - g x)| ≤ C 2 * (n*δ)^2 := by
  have hC : 0 ≤ C 2 * δ^2 ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact .inr h
    left
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast h
    have h₂ : δ ≤ ζ := by nlinarith only [hn,h₁,hδ]
    have h := (abs_nonneg _).trans (second hs hδ h₂ hδ h₂ hx (by nlinarith only [hx',h₁,hδ]))
    simpa [sq] using h
  rcases hC with hC | rfl
  · have key : ∀ k ≤ n, |(g (x+k*δ) - g x) - k * (g (x+δ) - g x)| ≤ k * (n * (C 2 * δ^2)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h₀ := ih (by omega)
        have hkn : (k:ℝ) + 1 ≤ n := by exact_mod_cast hk
        have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg k
        have hstep : |(g (x+k*δ+δ) - g (x+k*δ)) - (g (x+δ) - g x)| ≤ n * (C 2 * δ^2) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk'
          · simpa using mul_nonneg (Nat.cast_nonneg n) hC
          have hk₁ : (0:ℝ) < k := Nat.cast_pos.mpr hk'
          have h₁ : (k:ℝ)*δ ≤ ζ := by nlinarith only [hkn,hδ,hn]
          have h₂ : δ ≤ ζ := by nlinarith only [hn,hkn,hδ,hk₀]
          refine (second hs hδ h₂ (mul_pos hk₁ hδ) h₁ hx (by nlinarith only [hx',hkn,hδ])).trans ?_
          calc
            _ = (k:ℝ) * (C 2 * δ^2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hkn]) hC
        have he : (g (x+((k+1:ℕ):ℝ)*δ) - g x) - ((k+1:ℕ):ℝ) * (g (x+δ) - g x) =
            ((g (x+k*δ) - g x) - k * (g (x+δ) - g x)) +
              ((g (x+k*δ+δ) - g (x+k*δ)) - (g (x+δ) - g x)) := by
          have : x + ((k+1:ℕ):ℝ)*δ = x + k*δ + δ := by push_cast; ring
          rw [this]
          push_cast
          ring
        rw [he]
        refine (abs_add_le _ _).trans ((add_le_add h₀ hstep).trans_eq ?_)
        push_cast
        ring
    refine (key n le_rfl).trans_eq ?_
    ring
  simp

theorem compare {δ η x : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ δ) (hδ' : δ ≤ ζ)
    (hx : a < x) (hx' : x + δ + δ < b) :
    |quotient g δ x - quotient g η x| ≤ 2 * C 1 * (η/δ) + C 2 * δ := by
  let n := ⌊δ/η⌋₊
  have hn : (n:ℝ) * η ≤ δ := by
    have := Nat.floor_le (show 0 ≤ δ/η by positivity)
    rwa [le_div_iff₀ hη] at this
  have hn' : δ < n*η + η := by
    have := Nat.lt_floor_add_one (δ/η)
    rw [div_lt_iff₀ hη] at this
    linarith only [this]
  have hn₁ : 1 ≤ n := (Nat.one_le_floor_iff _).mpr ((one_le_div hη).mpr hηδ)
  have hn₂ : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  let ρ := δ - n*η
  have hρ : 0 ≤ ρ := sub_nonneg.mpr hn
  have hρ' : ρ ≤ η := by unfold ρ; linarith only [hn']
  have hC₁ : 0 ≤ C 1 := by
    have h := (abs_nonneg _).trans (first hs hη (hηδ.trans hδ') hx (by linarith only [hx',hηδ,hδ]))
    exact le_of_mul_le_mul_right (by simpa using h) hη
  have hC₂ : 0 ≤ C 2 := by
    have h := (abs_nonneg _).trans (second hs hη (hηδ.trans hδ') hη (hηδ.trans hδ') hx
      (by linarith only [hx',hηδ]))
    exact le_of_mul_le_mul_right (by simpa using h) (mul_pos hη hη)
  have h₁ : |g (x+δ) - g (x+n*η)| ≤ C 1 * η := by
    rcases hρ.eq_or_lt with h₀ | h₀
    · have : x + δ = x + n*η := by unfold ρ at h₀; linarith only [h₀]
      rw [this,sub_self,abs_zero]
      positivity
    have h := first hs h₀ (hρ'.trans (hηδ.trans hδ')) (x := x+n*η) (by nlinarith only [hx,hn₂,hη])
      (by unfold ρ; linarith only [hx',hδ])
    have he : x + n*η + ρ = x + δ := by unfold ρ; ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left hρ' hC₁)
  have h₂ := multiple hs hη hx n (hn.trans hδ') (by linarith only [hx',hn,hηδ])
  have h₃ : |g (x+η) - g x| ≤ C 1 * η := first hs hη (hηδ.trans hδ') hx (by
    linarith only [hx',hηδ,hδ])
  have he : δ * (quotient g δ x - quotient g η x) =
      (g (x+δ) - g (x+n*η)) + ((g (x+n*η) - g x) - n * (g (x+η) - g x)) -
        (ρ/η) * (g (x+η) - g x) := by
    unfold quotient ρ
    field_simp
    ring
  have hρη : |ρ/η| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one hη).mpr hρ'
  have h₄ : |(ρ/η) * (g (x+η) - g x)| ≤ C 1 * η := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρη).trans h₃
  have h₅ : (n*η)^2 ≤ δ^2 := pow_le_pow_left₀ (by positivity) hn 2
  have h₆ : δ * |quotient g δ x - quotient g η x| ≤ 2 * C 1 * η + C 2 * δ^2 := by
    rw [← abs_of_pos hδ,← abs_mul,abs_of_pos hδ,he]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₄).trans ?_)
    have := mul_le_mul_of_nonneg_left h₅ hC₂
    linarith only [this]
  refine le_of_mul_le_mul_left (h₆.trans_eq ?_) hδ
  field_simp

end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
