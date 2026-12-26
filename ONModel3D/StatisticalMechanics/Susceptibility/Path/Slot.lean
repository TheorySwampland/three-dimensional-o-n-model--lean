module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Graph
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Integral

/-! Three families of real slots. A vertex contributes a radial weight at the
sum of its three paired counts. Marking a slot gives the usual local pairing
factor, also when several slots are located at the same vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open Weight
open Stiffness.Spectator (unit even halves halves_unit tsum_unit soup soup_tsum soup_const_mul)

section

variable {I : Type} [Fintype I]

theorem even_tsum {ι : Type} (F : ι → (I → ℕ) → ℝ≥0∞) :
    even (fun q => ∑' i, F i q) = fun m => ∑' i, even (F i) m := by
  funext m
  simp only [even]
  rw [tsum_comm (f := fun i q => if m = q + q then halves q * F i q else 0)]
  refine tsum_congr fun q => ?_
  by_cases h : m = q + q
  · simp only [h, ite_true, ENNReal.tsum_mul_left]
  · simp [h]

theorem even_scale (a : ℝ≥0∞) (F : (I → ℕ) → ℝ≥0∞) :
    even (fun q => a * F q) = fun m => a * even F m := by
  funext m
  simp only [even, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  split_ifs <;> simp [mul_left_comm]

variable [DecidableEq I]

theorem even_mark (F : (I → ℕ) → ℝ≥0∞) (m : I → ℕ) (s : I) :
    even F (m + unit s) = 2⁻¹ * ((m s : ℝ≥0∞) *
      even (fun q => F (unit s + q)) (m - unit s)) := by
  by_cases hs : m s = 0
  · rw [hs, Nat.cast_zero, zero_mul, mul_zero, even]
    refine tsum_eq_zero_iff.mpr fun q => ite_eq_right fun h => ?_
    have hh := congrFun h s
    simp [unit, hs] at hh
    omega
  rw [even, tsum_unit _ s fun q hq h0 => by
    have := congrFun hq s
    simp [unit, h0] at this]
  simp only [even, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  have he : m + unit s = q + unit s + (q + unit s) ↔ m - unit s = q + q := by
    constructor
    · intro h
      funext z
      have := congrFun h z
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      omega
    · intro h
      funext z
      have := congrFun h z
      by_cases hz : z = s
      · subst z
        simp [unit] at this ⊢
        omega
      · simp [unit, hz] at this ⊢
        exact this
  simp only [he]
  split_ifs with h
  · have hm : (m s : ℝ≥0∞) = 2 * q s + 1 := by
      have hm := congrFun h s
      simp [unit] at hm
      exact_mod_cast (show m s = 2 * q s + 1 by omega)
    have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 :=
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    rw [halves_unit, add_comm (unit s), hm, ← mul_assoc (2⁻¹ : ℝ≥0∞), mul_add,
      ← mul_assoc (2⁻¹ : ℝ≥0∞) 2, h2, one_mul, mul_one, mul_assoc]
  · simp

end

abbrev Slot (V : Type) := Fin 3 × V
abbrev Degree (V : Type) := Slot V → ℕ
abbrev Link (V E : Type) := Fin 3 × (E ⊕ V)

variable {N : ℕ+} {V E : Type} [Fintype E] [DecidableEq V] {D : ℝ}
  (A : Frame N V E D) (f : V → ℝ)

def group : Degree V →+ (V → ℕ) where
  toFun m x := ∑ c, m (c,x)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]

@[simp] theorem group_unit (c : Fin 3) (x : V) : group (unit (c,x)) = unit x := by
  funext y
  by_cases hx : y = x
  · subst y
    simp [group, unit, Pi.single_apply]
  · simp [group, unit, hx]

def fieldRate (c : Fin 3) (x : V) : ℝ := if c = 0 then f x else 0

def linkRate : Link V E → ℝ
  | (_, .inl e) => A.J e
  | (c, .inr x) => fieldRate f c x

def ends : Link V E → Degree V
  | (c, .inl e) => unit (c, A.u e) + unit (c, A.v e)
  | (c, .inr x) => unit (c,x)

def price (l : Link V E) : ℝ≥0∞ := ENNReal.ofReal (linkRate A f l)

variable [Fintype V]

/-- Paired slot weights with insertion degrees p. The external radial
functional has not yet been applied. -/
def paired (p : Degree V) : Weight (V → ℕ) where
  read F := soup (ends A) (price A f) (even fun q => F (group q)) p
  read_tsum F := by
    rw [even_tsum (fun i q => F i (group q)), soup_tsum]
  read_scale a F := by
    rw [even_scale, soup_const_mul]

theorem paired_read (p : Degree V) (F : (V → ℕ) → ℝ≥0∞) :
    (paired A f p).read F = soup (ends A) (price A f) (even fun q => F (group q)) p := rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
