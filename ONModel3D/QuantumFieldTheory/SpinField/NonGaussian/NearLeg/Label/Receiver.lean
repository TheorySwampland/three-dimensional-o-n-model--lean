module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Weight

/-! The second copy has at most two double centers. At the bottom
of the induction use the reflected pair or the single remaining
ordinary partner. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

open MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Domain} {X Y P N Q Z : List Site}
    {r B C : ℝ} {w : Site → ℝ} {M m n : ℕ} {x y b : Site} {f : Site → Site}

structure Previous (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Domain)
    (w : Site → ℝ) (B : ℝ) (m n : ℕ) (C : ℝ) : Prop where
  one : 1 ≤ C
  level : Level ν D w B m (n+2*m+4) C

theorem Previous.receiver (g : Previous ν D w B m n C) (e : Estimate ν D w r B M)
    (h : Layout D (x::X) Y P N) (hm : X.length + Y.length ≤ m)
    (hf : Choice D f) (ha : ∀ y, Y = [y] → value ν [x] [y] [f y] [f x] ≤ B^2 * r^2)
    (hp : Y.Perm (y::Z)) :
    Bound ν w B C [x] [y] (Y.map f) (f x::Z) := by
  have hd : Y.length = Z.length + 1 := hp.length_eq
  by_cases h₂ : 2 ≤ m
  · refine g.level _ _ _ _ h₂ (by simp only [List.length_map,List.length_cons]; omega)
      (h.aux hf (V := [y]) hp (List.Subset.refl _)) ?_
    simp only [List.length_cons,List.length_nil,List.length_map]
    omega
  have hz : Z = [] := List.length_eq_zero_iff.mp (by omega)
  subst Z
  have hy := List.perm_singleton.mp hp
  have hx := h.pos.center _ List.mem_cons_self
  have ht := h.neg.center y (by simp [hy])
  subst Y
  refine Bound.mono e (C := 1) ?_ g.one
  simpa only [Bound,cost,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    price_cons,price_nil,e.near x hx _ (hf x hx).1,e.near y ht _ (hf y ht).1,
    one_mul,mul_one,mul_assoc,show 0+1+(0+1) = 2 by decide,← sq r] using ha y rfl

theorem Previous.partner (g : Previous ν D w B m n C) (e : Estimate ν D w r B M)
    (h : Layout D (x::X) Y P N) (hm : X.length + Y.length ≤ m)
    (hf : Choice D f) (ha : ∀ z ∈ D.sites, z ≠ x → value ν [x] [] [] [z,f x] ≤ B * w z * r)
    (hb : b ∈ N) :
    Bound ν w B C [x] [] (Y.map f) (b::f x::Y) := by
  by_cases h₁ : 1 ≤ m
  · refine g.level _ _ _ _ h₁ (by simp only [List.length_map,List.length_cons]; omega)
      (h.partner hf hb) ?_
    simp only [List.length_cons,List.length_nil,List.length_map]
    omega
  have he : Y = [] := List.length_eq_zero_iff.mp (by omega)
  subst Y
  have hx := h.pos.center _ List.mem_cons_self
  have hb' : b ≠ x := fun heq => h.pos.distinct _ List.mem_cons_self (heq ▸ hb)
  refine Bound.mono e (C := 1) ?_ g.one
  simpa only [Bound,cost,List.map_nil,List.length_cons,List.length_nil,
    price_cons,price_nil,e.near x hx _ (hf x hx).1,one_mul,mul_one,Nat.add_zero,
    pow_one,mul_assoc] using ha b (h.right b hb) hb'

theorem Previous.shift (g : Previous ν D w B m n C)
    (h : Layout D (x::X) Y P N) (hm : X.length + Y.length ≤ m)
    (hf : Choice D f) (hp : (Y.map f).Perm (b::Q)) :
    Bound ν w B C [x] [] Q (f x::Y) := by
  have he := hp.length_eq
  rw [List.length_map,List.length_cons] at he
  have hq : Q ⊆ Y.map f := fun _ h => hp.mem_iff.mpr (List.mem_cons_of_mem _ h)
  refine g.level _ _ _ _ (by change 1 ≤ m; omega)
    (by simp only [List.length_cons]; omega) (h.aux hf (V := []) (.refl _) hq) ?_
  simp only [List.length_cons,List.length_nil]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
