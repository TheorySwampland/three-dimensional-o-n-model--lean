module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Reading

/-! The loop correction for a graph with a chart. A clock is
evaluated in chart coordinates, while every bridge continues
to use its actual graph and residual radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge
open Long.Cone
open Long.Cone.State (Window place potential green)
open Height.Wave (Space)
open scoped ENNReal Topology
open Long.Cone.Full (mean mean_nonneg left marked corner left_mem spent_mem
  power_lower power_cubic power_upper unit unit_pos)

section
variable (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
  {φ : Space → ℝ} {r : S.I → ℝ}

/-- The clock with one fixed window. -/
def tick (φ : Space → ℝ) (r : S.I → ℝ) : ℝ :=
  (∑ y, φ (place v S.o (S.loc y)) * (S.q y-r y)) / unit ν v

theorem clocks_nil : clocks S ν v [] r = 1 := rfl
theorem clocks_cons (l : List (Space → ℝ)) :
    clocks S ν v (φ :: l) r = tick S ν v φ r * clocks S ν v l r := by
  rw [clocks,List.map_cons,List.prod_cons]
  rfl

theorem tick_nonneg (hν : IsFreeBoundaryState betaChi ν) (hφ : ∀ x, 0 ≤ φ x) (hr : r ≤ S.q) :
    0 ≤ tick S ν v φ r :=
  div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hφ _) (sub_nonneg.mpr (hr y)))
    (unit_pos ν v hν).le

@[fun_prop] theorem continuous_tick : Continuous (tick S ν v φ) := by
  unfold tick
  fun_prop

/-- The total weight of a clock. -/
def total (φ : Space → ℝ) : ℝ := (∑ y : S.I, φ (place v S.o (S.loc y))) / unit ν v

/-- The normalised weight of the rooted loops. -/
def chance (φ : Space → ℝ) (y : S.I) : ℝ := φ (place v S.o (S.loc y)) / unit ν v / total S ν v φ

theorem chance_nonneg (hν : IsFreeBoundaryState betaChi ν) (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ chance S ν v φ := fun _ => div_nonneg (div_nonneg (hφ _) (unit_pos ν v hν).le)
  (div_nonneg (Finset.sum_nonneg fun _ _ => hφ _) (unit_pos ν v hν).le)

theorem chance_sum (h : 0 < total S ν v φ) : ∑ y, chance S ν v φ y = 1 := by
  simp only [chance]
  rw [← Finset.sum_div,← Finset.sum_div]
  exact div_self h.ne'

theorem left_tick (n : ℕ) : left (chance S ν v φ) n S.q r =
    (1 - tick S ν v φ r / total S ν v φ)^n := by
  unfold left tick
  refine congrArg (fun t => (1-t)^n) ?_
  rw [Finset.sum_div,Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => by rw [chance]; ring

end

section
variable {S : Arrival} {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ} {l m j : ℝ}
  {ω κ ζ φ : Space → ℝ} {r : S.I → ℝ} {a b : S.I}

/-- The number of loops that gives the clock the coefficient l. -/
def rounds (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (l : ℝ)
    (ζ : Space → ℝ) : ℕ := ⌈l * total S ν v ζ⌉₊

abbrev weight (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (l : ℝ)
    (ζ : Space → ℝ) (r : S.I → ℝ) : ℝ := left (chance S ν v ζ) (rounds S ν v l ζ) S.q r

/-- The deficit of a marked short pair with loops, below the common bound. -/
def deficit (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (l M : ℝ)
    (κ ζ : Space → ℝ) (x : S.I) : ℝ :=
  M - 2 * ∑ b, ∑ c, κ (place v S.o (S.loc b)) * κ (place v S.o (S.loc c)) *
    mean S.graph S.q b c (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x)

structure Local (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (l : ℝ)
    (ζ : Space → ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  low : 0 ≤ S.q
  high : S.q ≤ 1
  rate : 1/2 ≤ l
  nonneg : ∀ x, 0 ≤ ζ x
  many : 1 ≤ l * total S ν v ζ

namespace Local

theorem total_pos (h : Local S ν v l ζ) : 0 < total S ν v ζ :=
  pos_of_mul_pos_right (zero_lt_one.trans_le h.many) (by linarith [h.rate])

theorem chance_sum (h : Local S ν v l ζ) : ∑ y, chance S ν v ζ y = 1 := Arrival.chance_sum S ν v h.total_pos

theorem chance_nonneg (h : Local S ν v l ζ) : 0 ≤ chance S ν v ζ := Arrival.chance_nonneg S ν v h.free h.nonneg

theorem bounds (h : Local S ν v l ζ) (hr : 0 ≤ r) (hu : r ≤ S.q) :
    0 ≤ weight S ν v l ζ r ∧ weight S ν v l ζ r ≤ 1 ∧
    1 - 2*l*tick S ν v ζ r ≤ weight S ν v l ζ r ∧
    (1-tick S ν v ζ r)^2*(1-2*l*tick S ν v ζ r) ≤ weight S ν v l ζ r ∧
    weight S ν v l ζ r ≤ Real.exp (-(l/2)) + 4*(1-tick S ν v ζ r)^2 := by
  have hm := left_mem h.chance_nonneg h.chance_sum (rounds S ν v l ζ) hr hu h.high
  have hs := spent_mem h.chance_nonneg h.chance_sum hr hu h.high
  have ht := tick_nonneg S ν v h.free h.nonneg hu
  have hl : 0 < l := by linarith [h.rate]
  have he : tick S ν v ζ r / total S ν v ζ = l*tick S ν v ζ r/(l*total S ν v ζ) :=
    (mul_div_mul_left _ _ hl.ne').symm
  have h1 : l*tick S ν v ζ r/(l*total S ν v ζ) ≤ 1 := by
    rw [← he]
    refine le_trans (le_of_eq ?_) hs.2
    rw [tick,Finset.sum_div,Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by rw [chance]; ring
  have hw : weight S ν v l ζ r = (1-l*tick S ν v ζ r/(l*total S ν v ζ))^⌈l*total S ν v ζ⌉₊ := by
    rw [weight,left_tick,he]
    rfl
  refine ⟨hm.1,hm.2,?_,?_,?_⟩ <;> rw [hw]
  · exact power_lower h.many hl.le ht h1
  · exact power_cubic h.many h.rate ht h1
  · exact power_upper h.many hl.le ht h1

theorem integrable (h : Local S ν v l ζ) {f : (S.I → ℝ) → ℝ} (hf : Continuous f) (a b : S.I) :
    Integrable (fun t : History S.I => f (t 0)) (Marked.law S.graph S.q a b) :=
  Chain.integrable_end S.graph h.low a b hf

theorem mean_mono (h : Local S ν v l ζ) {f g : (S.I → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : ∀ r, 0 ≤ r → r ≤ S.q → f r ≤ g r) (a b : S.I) :
    mean S.graph S.q a b f ≤ mean S.graph S.q a b g :=
  integral_mono_ae (h.integrable hf a b) (h.integrable hg a b)
    ((Marked.law_bound S.graph a b h.low).mono fun _ ht => hh _ ht.1 ht.2)

theorem deficit_mem (h : Local S ν v l ζ) (hκ : ∀ x, 0 ≤ κ x) {M : ℝ} {x : S.I}
    (hM : ∑ b, ∑ c, κ (place v S.o (S.loc b)) * κ (place v S.o (S.loc c)) * pairResponse S.graph S.q b c x ≤ M) :
    0 ≤ deficit S ν v l M κ ζ x ∧ deficit S ν v l M κ ζ x ≤ M := by
  have hn (b c : S.I) : 0 ≤ mean S.graph S.q b c (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) :=
    mean_nonneg _ h.low (fun r h₀ h₁ => mul_nonneg (sub_nonneg.mpr (h₁ x)) (h.bounds h₀ h₁).1) b c
  constructor
  · refine sub_nonneg.mpr (le_trans ?_ hM)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hκ _) (hκ _))
    have hp : mean S.graph S.q b c (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) ≤
        mean S.graph S.q b c fun r => S.q x-r x := by
      refine h.mean_mono (by unfold marked; fun_prop) (by fun_prop) (fun r h₀ h₁ => ?_) b c
      exact mul_le_of_le_one_right (sub_nonneg.mpr (h₁ x)) (h.bounds h₀ h₁).2.1
    have ht : mean S.graph S.q b c (fun r => S.q x-r x) = pairResponse S.graph S.q b c x / 2 :=
      Chain.time_law S.graph h.low b c x
    linarith only [hp,ht]
  · refine sub_le_self _ (mul_nonneg zero_le_two (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (hκ _) (hκ _)) (hn b c)))

end Local

end

section
variable {S : Arrival} {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ} {l M f : ℝ}
  {ω κ ζ φ : Space → ℝ} {r : S.I → ℝ} {a b : S.I}

/-- A joint reading of clocks at a terminal window, before division by the row. -/
def gather (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (L : List (Space → ℝ)) (f : Space → ℝ) : ℝ :=
  ∑ b, f (place v S.o (S.loc b)) * mean S.graph S.q S.a b (clocks S ν v L)

theorem reading_eq (L : List (Space → ℝ)) (f : Space → ℝ) :
    reading S ν v L f = gather S ν v L f / S.row v := rfl

@[fun_prop] theorem continuous_clocks (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (v : ℕ) (L : List (Space → ℝ)) : Continuous (clocks S ν v L) := by
  induction L with
  | nil => exact continuous_const
  | cons φ L ih =>
    rw [show clocks S ν v (φ :: L) = fun r => tick S ν v φ r * clocks S ν v L r from
      funext fun r => clocks_cons S ν v L]
    exact (continuous_tick S ν v).mul ih

theorem clocks_one (φ : Space → ℝ) (r : S.I → ℝ) : clocks S ν v [φ] r = tick S ν v φ r := by
  rw [clocks_cons,clocks_nil,mul_one]

namespace Local

theorem mean_combine (h : Local S ν v l ζ) {f₀ f₁ f₂ f₃ : (S.I → ℝ) → ℝ} (h₀ : Continuous f₀)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (c₀ c₁ c₂ c₃ : ℝ) (a b : S.I) :
    mean S.graph S.q a b (fun r => c₀*f₀ r + c₁*f₁ r + c₂*f₂ r + c₃*f₃ r) =
      c₀*mean S.graph S.q a b f₀ + c₁*mean S.graph S.q a b f₁ + c₂*mean S.graph S.q a b f₂ +
        c₃*mean S.graph S.q a b f₃ := by
  have i₀ := (h.integrable h₀ a b).const_mul c₀
  have i₁ := (h.integrable h₁ a b).const_mul c₁
  have i₂ := (h.integrable h₂ a b).const_mul c₂
  have i₃ := (h.integrable h₃ a b).const_mul c₃
  have e₁ := integral_add i₀ i₁
  have e₂ := integral_add (i₀.add i₁) i₂
  have e₃ := integral_add ((i₀.add i₁).add i₂) i₃
  simp only [integral_const_mul,Pi.add_apply] at e₁ e₂ e₃
  unfold mean
  rw [e₃,e₂,e₁]

theorem mean_cubic (h : Local S ν v l ζ) (a b : S.I) :
    mean S.graph S.q a b (clocks S ν v []) - (2+2*l)*mean S.graph S.q a b (clocks S ν v [ζ]) +
      (1+4*l)*mean S.graph S.q a b (clocks S ν v [ζ,ζ]) -
        2*l*mean S.graph S.q a b (clocks S ν v [ζ,ζ,ζ]) ≤
      mean S.graph S.q a b (weight S ν v l ζ) := by
  have hc (L : List (Space → ℝ)) : Continuous (clocks S ν v L) := continuous_clocks S ν v L
  have he := h.mean_combine (hc []) (hc [ζ]) (hc [ζ,ζ]) (hc [ζ,ζ,ζ]) 1 (-(2+2*l)) (1+4*l) (-(2*l)) a b
  refine le_trans (le_of_eq ?_) (he.symm.trans_le (h.mean_mono (by fun_prop) (by fun_prop)
    (fun r h₀ h₁ => ?_) a b))
  · ring
  refine le_trans (le_of_eq ?_) (h.bounds h₀ h₁).2.2.2.1
  simp only [clocks_cons,clocks_nil]
  ring

theorem mean_marked (h : Local S ν v l ζ) (hω : ∀ x, 0 ≤ ω x) (a b : S.I) :
    ∑ x, ω (place v S.o (S.loc x)) * mean S.graph S.q a b
        (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) ≤
      unit ν v * ((Real.exp (-(l/2))+4)*mean S.graph S.q a b (clocks S ν v [ω]) -
        8*mean S.graph S.q a b (clocks S ν v [ω,ζ]) + 4*mean S.graph S.q a b (clocks S ν v [ω,ζ,ζ])) := by
  have hc (L : List (Space → ℝ)) : Continuous (clocks S ν v L) := continuous_clocks S ν v L
  have hm (x : S.I) : Integrable (fun t : History S.I => ω (place v S.o (S.loc x)) *
      marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x (t 0)) (Marked.law S.graph S.q a b) :=
    h.integrable (f := fun r => ω (place v S.o (S.loc x)) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r)
      (by unfold marked; fun_prop) a b
  have he := h.mean_combine (hc [ω]) (hc [ω,ζ]) (hc [ω,ζ,ζ]) (hc []) (unit ν v*(Real.exp (-(l/2))+4))
    (-(unit ν v*8)) (unit ν v*4) 0 a b
  have hs : ∑ x, ω (place v S.o (S.loc x)) * mean S.graph S.q a b
      (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) = mean S.graph S.q a b fun r =>
        ∑ x, ω (place v S.o (S.loc x)) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r := by
    unfold mean
    simp only [← integral_const_mul]
    exact (integral_finsetSum _ fun x _ => hm x).symm
  rw [hs]
  refine (h.mean_mono (by unfold marked; fun_prop) (by fun_prop) (fun r h₀ h₁ => ?_) a b).trans
    (he.trans_le (le_of_eq (by ring)))
  have hu := unit_pos ν v h.free
  have hw : ∑ x, ω (place v S.o (S.loc x)) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r =
      unit ν v * (tick S ν v ω r * weight S ν v l ζ r) := by
    rw [← mul_assoc,tick,mul_div_cancel₀ _ hu.ne',Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => (mul_assoc ..).symm
  rw [hw]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.bounds h₀ h₁).2.2.2.2
    (tick_nonneg S ν v h.free hω h₁)) hu.le).trans_eq ?_
  simp only [clocks_cons,clocks_nil]
  ring

theorem step (h : Local S ν v l ζ) (hκ : ∀ x, 0 ≤ κ x) (hω : ∀ x, 0 ≤ ω x) (hf₀ : 0 ≤ f) (hM₀ : 0 ≤ M)
    (hM : ∀ x : S.I, ω (place v S.o (S.loc x)) ≠ 0 → ∑ b, ∑ c, κ (place v S.o (S.loc b)) *
      κ (place v S.o (S.loc c)) * pairResponse S.graph S.q b c x ≤ M)
    (hf : ∀ x : S.I, ω (place v S.o (S.loc x)) ≠ 0 →
      ∑ b, κ (place v S.o (S.loc b)) * response S.graph S.q b x ≤ f) :
    M * (gather S ν v [] ω - (2+2*l)*gather S ν v [ζ] ω + (1+4*l)*gather S ν v [ζ,ζ] ω -
        2*l*gather S ν v [ζ,ζ,ζ] ω) ≤
      4*f*unit ν v * ((Real.exp (-(l/2))+4)*gather S ν v [ω] κ - 8*gather S ν v [ω,ζ] κ +
        4*gather S ν v [ω,ζ,ζ] κ) +
      ∑ x, ω (place v S.o (S.loc x)) * deficit S ν v l M κ ζ x * response S.graph S.q S.a x := by
  let R (b x : S.I) := mean S.graph S.q S.a b (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x)
  have hR (b x : S.I) : 0 ≤ R b x := mean_nonneg _ h.low (fun r h₀ h₁ =>
    mul_nonneg (sub_nonneg.mpr (h₁ x)) (h.bounds h₀ h₁).1) S.a b
  have hx (x : S.I) : ω (place v S.o (S.loc x)) * (M * mean S.graph S.q S.a x (weight S ν v l ζ)) ≤
      4*f * (ω (place v S.o (S.loc x)) * ∑ b, κ (place v S.o (S.loc b)) * R b x) +
        ω (place v S.o (S.loc x)) * deficit S ν v l M κ ζ x * response S.graph S.q S.a x := by
    by_cases h0 : ω (place v S.o (S.loc x)) = 0
    · simp only [h0,zero_mul,mul_zero,add_zero,le_refl]
    have hc := corner S.graph h.chance_nonneg h.chance_sum h.low h.high (rounds S ν v l ζ)
      (κ := fun b => κ (place v S.o (S.loc b))) (fun b => hκ _) S.a x (hM x h0)
    have hs : 0 ≤ ∑ b, κ (place v S.o (S.loc b)) * R b x :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hκ _) (hR b x)
    have hb := mul_le_mul_of_nonneg_right (hf x h0) hs
    have ht := mul_le_mul_of_nonneg_left hc (hω (place v S.o (S.loc x)))
    have hb' := mul_le_mul_of_nonneg_left hb (hω (place v S.o (S.loc x)))
    change _ * (M * mean S.graph S.q S.a x (weight S ν v l ζ)) ≤ _ * (4*_*(∑ b, κ (place v S.o (S.loc b)) * R b x) +
      response S.graph S.q S.a x * deficit S ν v l M κ ζ x) at ht
    linarith only [ht,hb']
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hx x
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  refine le_trans ?_ (hsum.trans (add_le_add_left (?_ : _ ≤ _) _))
  · simp only [gather,Finset.mul_sum]
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.mean_cubic S.a x) hM₀)
      (hω (place v S.o (S.loc x)))
    refine le_trans (le_of_eq ?_) this
    ring
  · rw [mul_assoc (4*f)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he : ∑ x, ω (place v S.o (S.loc x)) * ∑ b, κ (place v S.o (S.loc b)) * R b x =
        ∑ b, κ (place v S.o (S.loc b)) * ∑ x, ω (place v S.o (S.loc x)) * R b x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    rw [he]
    refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h.mean_marked hω S.a b) (hκ _)).trans_eq ?_
    simp only [gather,Finset.mul_sum]
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Local

end

section
variable {S : Arrival} {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ} {l M : ℝ}
  {ω κ ζ : Space → ℝ}

namespace Local

theorem mean_lower (h : Local S ν v l ζ) (hω : ∀ x, 0 ≤ ω x) (a b : S.I) :
    unit ν v * (mean S.graph S.q a b (clocks S ν v [ω]) -
        2*l*mean S.graph S.q a b (clocks S ν v [ω,ζ])) ≤
      ∑ x, ω (place v S.o (S.loc x)) * mean S.graph S.q a b
        (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) := by
  have hc (L : List (Space → ℝ)) : Continuous (clocks S ν v L) := continuous_clocks S ν v L
  have hm (x : S.I) : Integrable (fun t : History S.I => ω (place v S.o (S.loc x)) *
      marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x (t 0)) (Marked.law S.graph S.q a b) :=
    h.integrable (f := fun r => ω (place v S.o (S.loc x)) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r)
      (by unfold marked; fun_prop) a b
  have he := h.mean_combine (hc [ω]) (hc [ω,ζ]) (hc []) (hc []) (unit ν v) (-(unit ν v*(2*l))) 0 0 a b
  have hs : ∑ x, ω (place v S.o (S.loc x)) * mean S.graph S.q a b
      (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x) = mean S.graph S.q a b fun r =>
        ∑ x, ω (place v S.o (S.loc x)) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r := by
    unfold mean
    simp only [← integral_const_mul]
    exact (integral_finsetSum _ fun x _ => hm x).symm
  rw [hs]
  refine (le_of_eq (by ring)).trans (he.symm.trans_le
    (h.mean_mono (by fun_prop) (by unfold marked; fun_prop) (fun r h₀ h₁ => ?_) a b))
  have hu := unit_pos ν v h.free
  have hw : ∑ x, ω (place v S.o (S.loc x)) * marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x r =
      unit ν v * (tick S ν v ω r * weight S ν v l ζ r) := by
    rw [← mul_assoc,tick,mul_div_cancel₀ _ hu.ne',Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => (mul_assoc ..).symm
  rw [hw]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.bounds h₀ h₁).2.2.1 (tick_nonneg S ν v h.free hω h₁)) hu.le)
  simp only [clocks_cons,clocks_nil]
  ring

theorem average (h : Local S ν v l ζ) (hκ : ∀ x, 0 ≤ κ x) (hω : ∀ x, 0 ≤ ω x) (M : ℝ) :
    ∑ x : S.I, ω (place v S.o (S.loc x)) * deficit S ν v l M κ ζ x ≤
      M * (∑ x : S.I, ω (place v S.o (S.loc x))) -
        2 * unit ν v * (between S ν v [ω] κ κ - 2*l*between S ν v [ω,ζ] κ κ) := by
  let R (b c x : S.I) := mean S.graph S.q b c (marked (chance S ν v ζ) (rounds S ν v l ζ) S.q x)
  let K (b c : S.I) := κ (place v S.o (S.loc b)) * κ (place v S.o (S.loc c))
  have hK (b c : S.I) : 0 ≤ K b c := mul_nonneg (hκ _) (hκ _)
  have he : ∑ x : S.I, ω (place v S.o (S.loc x)) * deficit S ν v l M κ ζ x =
      M * (∑ x : S.I, ω (place v S.o (S.loc x))) -
        2 * ∑ b, ∑ c, K b c * ∑ x, ω (place v S.o (S.loc x)) * R b c x := by
    have hs : ∑ b, ∑ c, K b c * ∑ x, ω (place v S.o (S.loc x)) * R b c x =
        ∑ x : S.I, ω (place v S.o (S.loc x)) * ∑ b, ∑ c, K b c * R b c x := by
      simp only [Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => mul_left_comm ..
    rw [hs,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      change _ * (M - 2 * ∑ b, ∑ c, K b c * R b c x) = _
      ring
  rw [he]
  refine sub_le_sub_left ?_ _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h.mean_lower hω b c) (hK b c))
  simp only [between,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

end Local

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end
