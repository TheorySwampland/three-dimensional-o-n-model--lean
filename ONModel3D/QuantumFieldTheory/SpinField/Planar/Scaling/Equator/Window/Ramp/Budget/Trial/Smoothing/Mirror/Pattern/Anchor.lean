module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Average

/-! An even test of two anchor signs is a linear combination of
one and their product. Each Walsh coefficient is bounded by the
mean absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {V : Type} {F : Test V} {c : V}

def minus (u : V → Bool) : V → Bool := fun i => !(u i)

theorem minus_involutive : Function.Involutive (minus (V := V)) :=
  fun _ => funext fun _ => Bool.not_not _

def mode (c : V) (p : Bool) : Test V :=
  fun u v => if p then sign (u c) * sign (v c) else 1

theorem mode_exchange (c : V) (p : Bool) : exchange (mode c p) = mode c p := by
  funext u v
  simp [exchange,mode,mul_comm]

def value (F : Test V) (e : Bool) : ℝ := F (fun _ => true) (fun _ => e)

theorem anchor_value (h : Reads {c} {c} F) (he : Symmetric F) (u v : V → Bool) :
    F u v = value F (u c == v c) := by
  have hh : F u v = F (fun _ => u c) (fun _ => v c) :=
    h _ _ _ _ (by simp) (by simp)
  rw [hh]
  cases h₁ : u c <;> cases h₂ : v c
  · exact he (fun _ => true) (fun _ => true)
  · exact he (fun _ => true) (fun _ => false)
  · rfl
  · rfl

theorem expansion (h : Reads {c} {c} F) (he : Symmetric F) (u v : V → Bool) :
    2 * F u v = (value F true + value F false) * mode c false u v +
      (value F true - value F false) * mode c true u v := by
  rw [anchor_value h he]
  cases h₁ : u c <;> cases h₂ : v c <;> simp [mode,h₁,h₂,sign] <;> ring

variable [Fintype V] [DecidableEq V]

theorem anchor_mean (h : Reads {c} {c} F) (he : Symmetric F) :
    |value F true| + |value F false| = 2 * mean F := by
  have hx (u v : V → Bool) :
      |value F true| + |value F false| = |F u v| + |F u (minus v)| := by
    rw [anchor_value h he u v, anchor_value h he u (minus v)]
    cases ha : u c <;> cases hb : v c <;> simp [minus,hb,add_comm]
  have hm (u : V → Bool) : (∑ v, |F u (minus v)|) = ∑ v, |F u v| :=
    Fintype.sum_bijective minus minus_involutive.bijective _ _ (fun _ => rfl)
  apply mul_right_cancel₀ (entries_pos V).ne'
  rw [← sum_constant, mul_assoc, mean_entries, two_mul]
  refine Eq.trans (b := ∑ u, ∑ v, (|F u v| + |F u (minus v)|)) ?_ ?_
  · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hx u v
  · simp only [Finset.sum_add_distrib,hm]

theorem anchor_score {D : Test V} {A : ℝ} (h : Reads {c} {c} F) (he : Symmetric F)
    (hd : ∀ p : Bool, |score D (mode c p)| ≤ A) :
    |score D F| ≤ 4 * A * mean F := by
  have ha := (abs_nonneg _).trans (hd false)
  have h₀ := (abs_add_le ..).trans_eq (anchor_mean h he)
  have h₁ := (abs_sub ..).trans_eq (anchor_mean h he)
  have hv : 2 * score D F =
      (value F true + value F false) * score D (mode c false) +
      (value F true - value F false) * score D (mode c true) := by
    simp only [score,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_assoc,expansion h he]
    ring
  have hm := mean_nonneg F
  have ht := (abs_add_le _ _).trans (add_le_add
    ((abs_mul _ _).trans_le (mul_le_mul h₀ (hd false) (abs_nonneg _) (by positivity)))
    ((abs_mul _ _).trans_le (mul_le_mul h₁ (hd true) (abs_nonneg _) (by positivity))))
  rw [← hv,abs_mul,abs_of_pos zero_lt_two] at ht
  linarith only [ht,mul_nonneg ha hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
end
