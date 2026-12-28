module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Pair

/-! The two orders of the pair form one signed radial packet. Its square is a
four-point response at the product of the two widths, so one fixed outer pair
controls every narrow pair against all exterior magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion.Radial
open Filter MeasureTheory
open scoped Topology

variable {K : Kernel 2} {Δ B h t : ℝ} {v : Point 2} {n : ℕ}

/-- The two color orders of a determinant. -/
def colors (s : Bool) : Fin 2 → Fin 2 := if s then ![0, 1] else ![1, 0]

def sign (s : Bool) : ℝ := if s then 1 else -1

theorem axis_ne (hv : radius v = 1) : v ≠ 0 := by
  rintro rfl
  norm_num [radius] at hv

theorem radius_leg (hv : radius v = 1) (hh : 0 < h) : radius (h • v) = h := by
  rw [radius_smul hh.le, hv, mul_one]

/-- A pair centered at the origin as a word in the punctured ball. -/
def packet (hv : radius v = 1) (hh : 0 < h) (h1 : h < 1) (s : Bool) : Word where
  length := 2
  label := colors s
  point := ![-(h • v), h • v]
  distinct := injective_two fun he =>
    smul_ne_zero hh.ne' (axis_ne hv) (neg_eq_self.mp he)
  nonzero j := by
    fin_cases j <;> simp [smul_ne_zero hh.ne' (axis_ne hv)]
  inside j := by
    fin_cases j <;> simpa [radius_neg, radius_leg hv hh] using h1

theorem packet_scale (hv : radius v = 1) (hh : 0 < h) (h1 : h < 1) (s : Bool) (Δ : ℝ) :
    (packet hv hh h1 s).scale Δ = h ^ (2 * Δ) * h ^ (2 * Δ) := by
  change (∏ j : Fin 2, radius (![-(h • v), h • v] j) ^ (2 * Δ)) = _
  simp [Fin.prod_univ_two, radius_neg, radius_leg hv hh]

theorem packet_outer (hv : radius v = 1) (hh : 0 < h) (h1 : h < 1) (s : Bool) :
    (packet hv hh h1 s).outer = ![-(h⁻¹ • v), h⁻¹ • v] := by
  change inversion ∘ ![-(h • v), h • v] = _
  have he : (h ^ 2)⁻¹ * h = h⁻¹ := by field_simp
  funext j
  fin_cases j <;> simp [inversion, radius_neg, radius_leg hv hh, smul_neg, smul_smul, he]

def weight (Δ B h : ℝ) (s : Bool) : ℝ := strength Δ B h * sign s

/-- The signed packet reads the determinant on every exterior word. -/
theorem response_packet (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hv : radius v = 1) (hh : 0 < h) (h1 : h < 1) (B : ℝ) (b : Word) :
    response (magneticExtension K) Δ (packet hv hh h1) (weight Δ B h) b =
      (b.scale Δ)⁻¹ * pair K Δ B h v 0 b.label b.outer := by
  have hs (s : Bool) : pairing (magneticExtension K) Δ (packet hv hh h1 s) b =
      (b.scale Δ)⁻¹ * K (b.length + 2)
        (word (colors s 0) (colors s 1) b.label) (ends h v 0 b.outer) := by
    have hl : colors s = ![colors s 0, colors s 1] := by
      funext i
      fin_cases i <;> rfl
    have ha : Function.Injective (Fin.append ![-(h • v), h • v] b.outer) :=
      Fin.append_injective_iff.mpr ⟨(packet hv hh h1 s).distinct, b.outer_distinct,
        fun k j he => (((packet hv hh h1 s).inside k).trans (b.outside j)).ne
          (congrArg radius he)⟩
    rw [pairing_right hc]
    refine congrArg ((b.scale Δ)⁻¹ * ·) ?_
    change spin (magneticExtension K) (2 + b.length) (Fin.append (colors s) b.label)
      (Fin.append ![-(h • v), h • v] b.outer) = _
    rw [hl, spin_append_two hc _ _ _ _ _ _ ha]
    have hw : (Fin.cons (.inl (colors s 0)) (Fin.cons (.inl (colors s 1)) (.inl ∘ b.label)) :
        Fin (b.length + 2) → Fin 2 ⊕ Tensor) =
        .inl ∘ word (colors s 0) (colors s 1) b.label := by
      rw [word, Fin.comp_cons, Fin.comp_cons]
    have hx : (Fin.cons (-(h • v)) (Fin.cons (h • v) b.outer) : Config 2 (b.length + 2)) =
        ends h v 0 b.outer := by rw [ends, zero_sub, zero_add]
    exact (congrFun (congrArg _ hw) _).trans ((congrFun (magneticExtension_spin K _ _) _).trans
      (congrArg _ hx))
  have h₀ : pairing (magneticExtension K) Δ (packet hv hh h1 true) b =
      (b.scale Δ)⁻¹ * K (b.length + 2) (word 0 1 b.label) (ends h v 0 b.outer) := hs true
  have h₁ : pairing (magneticExtension K) Δ (packet hv hh h1 false) b =
      (b.scale Δ)⁻¹ * K (b.length + 2) (word 1 0 b.label) (ends h v 0 b.outer) := hs false
  rw [response, Fintype.sum_bool, h₀, h₁]
  simp only [weight, sign, pair, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The response of a narrow pair to one fixed outer pair. -/
def profile (K : Kernel 2) (Δ B : ℝ) (v : Point 2) (u : ℝ) : ℝ :=
  ∑ s, weight Δ B 1 s * pair K Δ B u v 0 (colors s) ![-v, v]

private theorem weight_scale (hv : radius v = 1) (ht : 0 < t) (h1 : t < 1)
    (Δ B : ℝ) (s : Bool) :
    weight Δ B t s * ((packet hv ht h1 s).scale Δ)⁻¹ =
      weight Δ B 1 s * t ^ (-((2 : ℕ) : ℝ) * Δ - 2) := by
  have ha := strength_mul Δ B ht one_pos
  rw [mul_one] at ha
  have he : t ^ (2 * Δ - 2) * (t ^ (2 * Δ) * t ^ (2 * Δ))⁻¹ =
      t ^ (-((2 : ℕ) : ℝ) * Δ - 2) := by
    rw [← Real.rpow_add ht, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 1
    norm_num
    ring
  rw [weight, weight, ha, packet_scale, ← he]
  ring

theorem product_packet (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hk : Conformal K Δ) (hv : radius v = 1) (hh : 0 < h) (h1 : h < 1)
    (ht : 0 < t) (t1 : t < 1) (B : ℝ) :
    product (magneticExtension K) Δ (packet hv hh h1) (weight Δ B h)
      (packet hv ht t1) (weight Δ B t) = profile K Δ B v (t * h) := by
  rw [product, Finset.sum_comm, profile]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hm := move_pair hk ht hh hv B (packet hv ht t1 s).label
    (packet hv ht t1 s).outer_distinct
    (fun j => h1.trans ((packet hv ht t1 s).outside j)) 0
  have he : (fun j => t • (packet hv ht t1 s).outer j + 0) = ![-v, v] := by
    rw [packet_outer]
    funext j
    fin_cases j
    · change t • -(t⁻¹ • v) + 0 = -v
      rw [smul_neg, smul_inv_smul₀ ht.ne', add_zero]
    · change t • (t⁻¹ • v) + 0 = v
      rw [smul_inv_smul₀ ht.ne', add_zero]
  have hr := response_packet hc hv hh h1 B (packet hv ht t1 s)
  rw [he] at hm
  change _ = weight Δ B 1 s * pair K Δ B (t * h) v 0 (packet hv ht t1 s).label ![-v, v]
  rw [hm]
  calc
    _ = weight Δ B t s * response (magneticExtension K) Δ (packet hv hh h1)
        (weight Δ B h) (packet hv ht t1 s) := by
      rw [response, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [hr, ← mul_assoc, weight_scale hv ht t1, mul_assoc]
      rfl

theorem profile_nonneg (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hk : Conformal K Δ) (hv : radius v = 1) (B : ℝ) (hh : 0 < h) (h1 : h < 1) :
    0 ≤ profile K Δ B v (h ^ 2) := by
  rw [pow_two, ← product_packet hc hk hv hh h1 hh h1 B]
  exact pairing_nonneg hc _ _

/-- The width enters the square only through the four-point profile. -/
theorem pair_sq_le (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hk : Conformal K Δ) (hv : radius v = 1) (hh : 0 < h) (h1 : h < 1) (B : ℝ)
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (y i)) :
    pair K Δ B h v 0 l y ^ 2 ≤
      profile K Δ B v (h ^ 2) * majorant (magneticExtension K) Δ l y := by
  have hm : pair K Δ B h v 0 l y = (external l hy hd).scale Δ *
      response (magneticExtension K) Δ (packet hv hh h1) (weight Δ B h)
        (external l hy hd) := by
    rw [response_packet hc, mul_inv_cancel_left₀ ((external l hy hd).scale_pos Δ).ne',
      external_outer]
    rfl
  rw [hm, mul_pow, majorant_eq _ Δ l hy hd, mul_left_comm, pow_two h,
    ← product_packet hc hk hv hh h1 hh h1 B]
  exact mul_le_mul_of_nonneg_left (response_sq_le hc _ _ _) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
