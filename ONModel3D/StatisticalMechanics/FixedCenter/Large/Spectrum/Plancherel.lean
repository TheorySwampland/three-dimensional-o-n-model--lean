module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Transverse
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! Fourier transform on the periodic prism. A real kernel which is even in
every coordinate acts on the squared transform by its cosine symbol,
center/frequency.md, lines 70–78. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open scoped ComplexConjugate

variable {n M : ℕ} [NeZero n] [NeZero M]

abbrev Prism (n M : ℕ) : Type := ZMod n × ZMod M × ZMod M

def character (k x : Prism n M) : ℂ := wind k.1 x.1 * (wind k.2.1 x.2.1 * wind k.2.2 x.2.2)

theorem character_add (k x y : Prism n M) :
    character k (x+y) = character k x * character k y := by
  simp only [character,Prod.fst_add,Prod.snd_add,wind_add]
  ring

theorem character_neg (k x : Prism n M) : character k (-x) = conj (character k x) := by
  simp only [character,Prod.fst_neg,Prod.snd_neg,wind_neg,map_mul]

theorem character_zero (k : Prism n M) : character k 0 = 1 := by
  simp only [character,Prod.fst_zero,Prod.snd_zero,wind_comm _ 0,wind_zero,mul_one]

theorem character_comm (k x : Prism n M) : character k x = character x k := by
  simp only [character,wind_comm k.1,wind_comm k.2.1,wind_comm k.2.2]

theorem character_mul_conj (k x : Prism n M) : character k x * conj (character k x) = 1 := by
  rw [← character_neg,← character_add,add_neg_cancel,character_zero]

theorem sum_wind {L : ℕ} [NeZero L] (x : ZMod L) :
    ∑ k, wind k x = if x = 0 then (L : ℂ) else 0 := by
  have h := AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar L)
  rw [ZMod.card] at h
  refine h.trans ?_
  split_ifs <;> simp

theorem sum_character (x : Prism n M) :
    ∑ k, character k x = if x = 0 then ((n * M^2 : ℕ) : ℂ) else 0 := by
  have h : ∑ k, character k x =
      (∑ a, wind a x.1) * ((∑ b, wind b x.2.1) * ∑ c, wind c x.2.2) := by
    simp only [character,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
  rw [h,sum_wind,sum_wind,sum_wind]
  by_cases h0 : x = 0
  · subst h0
    simp only [Prod.fst_zero,Prod.snd_zero,ite_true]
    push_cast
    ring
  · rw [ite_eq_right h0]
    by_cases h1 : x.1 = 0
    · by_cases h2 : x.2.1 = 0
      · have h3 : x.2.2 ≠ 0 := fun h3 => h0 (Prod.ext h1 (Prod.ext h2 h3))
        rw [ite_eq_right h3,mul_zero,mul_zero]
      · rw [ite_eq_right h2,zero_mul,mul_zero]
    · rw [ite_eq_right h1,zero_mul]

def transform (α : Prism n M → ℝ) (k : Prism n M) : ℂ := ∑ x, α x * character k x

theorem plancherel_kernel (α ψ : Prism n M → ℝ) :
    ∑ k, transform ψ k * (transform α k * conj (transform α k)) =
      ((n * M^2 : ℕ) : ℂ) * ∑ x, ∑ y, (α x * α y * ψ (y-x) : ℝ) := by
  have h1 (k : Prism n M) : transform ψ k * (transform α k * conj (transform α k)) =
      ∑ x, ∑ y, ∑ z, ((α x * α y * ψ z : ℝ) : ℂ) * character k (z + (x-y)) := by
    have hc : conj (transform α k) = ∑ y, α y * character k (-y) := by
      rw [transform,map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul,Complex.conj_ofReal,character_neg]
    rw [hc,transform,transform,Finset.sum_mul_sum,Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [character_add,sub_eq_add_neg,character_add]
    push_cast
    ring
  simp only [h1]
  rw [Finset.sum_comm,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,sum_character]
  rw [Finset.sum_eq_single (y-x)]
  · rw [show y - x + (x - y) = 0 by abel,ite_eq_left rfl,mul_comm]
  · intro z _ hz
    rw [ite_eq_right (fun h => hz (by
      rw [eq_neg_of_add_eq_zero_left h]
      abel)),mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The power of a function at a frequency. -/
def power (α : Prism n M → ℝ) (k : Prism n M) : ℝ := Complex.normSq (transform α k)

theorem power_nonneg (α : Prism n M → ℝ) (k : Prism n M) : 0 ≤ power α k :=
  Complex.normSq_nonneg _

theorem sum_even {L : ℕ} [NeZero L] {f : ZMod L → ℝ} (hf : ∀ x, f (-x) = f x) (k : ZMod L) :
    ∑ x, (f x : ℂ) * wind k x = ((∑ x, f x * cosine k x : ℝ) : ℂ) := by
  have hs : ∑ x, f x * sine k x = 0 := by
    have h : ∑ x, f x * sine k x = -∑ x, f x * sine k x := by
      rw [← Finset.sum_neg_distrib,← Equiv.sum_comp (Equiv.neg (ZMod L)) (fun x => f x * sine k x)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Equiv.neg_apply,hf,sine_neg,mul_neg]
    linarith only [h]
  apply Complex.ext
  · rw [Complex.re_sum,Complex.ofReal_re]
    exact Finset.sum_congr rfl fun x _ => Complex.re_ofReal_mul _ _
  · rw [Complex.im_sum,Complex.ofReal_im,← hs]
    exact Finset.sum_congr rfl fun x _ => Complex.im_ofReal_mul _ _

/-- The cosine symbol of a kernel. -/
def cosineSymbol (ψ : Prism n M → ℝ) (k : Prism n M) : ℝ :=
  ∑ x, ψ x * (cosine k.1 x.1 * (cosine k.2.1 x.2.1 * cosine k.2.2 x.2.2))

theorem transform_even {ψ : Prism n M → ℝ} (h1 : ∀ x, ψ (-x.1,x.2) = ψ x)
    (h2 : ∀ x, ψ (x.1,-x.2.1,x.2.2) = ψ x) (h3 : ∀ x, ψ (x.1,x.2.1,-x.2.2) = ψ x)
    (k : Prism n M) : transform ψ k = cosineSymbol ψ k := by
  have e3 (a : ZMod n) (b : ZMod M) := sum_even (f := fun c => ψ (a,b,c)) (fun c => h3 (a,b,c)) k.2.2
  have e2 (a : ZMod n) := sum_even (f := fun b => ∑ c, ψ (a,b,c) * cosine k.2.2 c)
    (fun b => Finset.sum_congr rfl fun c _ => by rw [h2 (a,b,c)]) k.2.1
  have e1 := sum_even (f := fun a => ∑ b, (∑ c, ψ (a,b,c) * cosine k.2.2 c) * cosine k.2.1 b)
    (fun a => Finset.sum_congr rfl fun b _ => by
      congr 1
      exact Finset.sum_congr rfl fun c _ => by rw [h1 (a,b,c)]) k.1
  have hl : transform ψ k = ∑ a, (∑ b, (∑ c, (ψ (a,b,c) : ℂ) * wind k.2.2 c) * wind k.2.1 b) *
      wind k.1 a := by
    simp only [transform,character,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have hr : cosineSymbol ψ k = ∑ a, (∑ b, (∑ c, ψ (a,b,c) * cosine k.2.2 c) * cosine k.2.1 b) *
      cosine k.1 a := by
    simp only [cosineSymbol,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  rw [hl,hr,← e1]
  simp only [e3,e2]

theorem sum_symbol_power {ψ : Prism n M → ℝ} (h1 : ∀ x, ψ (-x.1,x.2) = ψ x)
    (h2 : ∀ x, ψ (x.1,-x.2.1,x.2.2) = ψ x) (h3 : ∀ x, ψ (x.1,x.2.1,-x.2.2) = ψ x)
    (α : Prism n M → ℝ) : ∑ k, cosineSymbol ψ k * power α k =
      (n * M^2 : ℕ) * ∑ x, ∑ y, α x * α y * ψ (y-x) := by
  have h := plancherel_kernel α ψ
  simp only [transform_even h1 h2 h3,Complex.mul_conj] at h
  exact_mod_cast h

theorem sum_power (α : Prism n M → ℝ) : ∑ k, power α k = (n * M^2 : ℕ) * ∑ x, α x^2 := by
  have h := plancherel_kernel α (fun x => if x = 0 then 1 else 0)
  have h0 (k : Prism n M) : transform (fun x : Prism n M => if x = 0 then (1:ℝ) else 0) k = 1 := by
    rw [transform,Finset.sum_eq_single 0]
    · rw [ite_eq_left rfl,character_zero,Complex.ofReal_one,mul_one]
    · intro x _ hx
      rw [ite_eq_right hx,Complex.ofReal_zero,zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have h2 (x : Prism n M) : ∑ y, α x * α y * (if y - x = 0 then (1:ℝ) else 0) = α x^2 := by
    rw [Finset.sum_eq_single x]
    · rw [sub_self,ite_eq_left rfl]
      ring
    · intro y _ hy
      rw [ite_eq_right (sub_ne_zero.mpr hy),mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  simp only [h0,one_mul,Complex.mul_conj,h2] at h
  exact_mod_cast h

/-- The transform of a translate. -/
theorem power_difference (α : Prism n M → ℝ) (h k : Prism n M) :
    power (fun x => α (x+h) - α x) k = Complex.normSq (character k h - 1) * power α k := by
  have he : transform (fun x => α (x+h) - α x) k =
      (conj (character k h) - 1) * transform α k := by
    have h1 : ∑ x, (α (x+h) : ℂ) * character k x = conj (character k h) * transform α k := by
      rw [← (Equiv.subRight h).sum_comp,transform,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Equiv.subRight_apply,sub_add_cancel,sub_eq_add_neg,character_add,character_neg]
      ring
    simp only [transform,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,one_mul]
    rw [h1]
    rfl
  have hn : Complex.normSq (conj (character k h) - 1) = Complex.normSq (character k h - 1) := by
    rw [← Complex.normSq_conj,map_sub,Complex.conj_conj,map_one]
  rw [power,he,map_mul,hn]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
