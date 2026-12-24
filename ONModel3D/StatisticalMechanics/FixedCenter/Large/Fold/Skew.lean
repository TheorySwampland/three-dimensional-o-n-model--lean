module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Diagonal

/-! The folded ring of diagonal layers is the quotient with the periods
`(h,h,0)`, `(n,-n,0)` and `(0,0,2h)`, continuity/fold-spectrum.md, sections 1
and 3. In every second cell the position in the layer moves with the layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory LeeYang PhaseDiagram

/-- The displacement collected in the reversed cells before layer `k`. -/
def shift (K k : ℕ) : ℕ := k / K / 2 * K + if Even (k / K) then 0 else k % K

theorem shift_succ {K : ℕ} (hK : 0 < K) (k : ℕ) :
    shift K (k + 1) = shift K k + if Even (k / K) then 0 else 1 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < K ∧ k = q * K + r :=
    ⟨k / K, k % K, Nat.mod_lt _ hK, (Nat.div_add_mod' k K).symm⟩
  have hd (s : ℕ) (hs : s < K) : (q * K + s) / K = q ∧ (q * K + s) % K = s := by
    rw [mul_comm]
    exact ⟨by rw [Nat.mul_add_div hK, Nat.div_eq_of_lt hs, add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]⟩
  simp only [shift, (hd r hr).1, (hd r hr).2]
  rcases Nat.lt_or_eq_of_le (show r + 1 ≤ K from hr) with h | h
  · rw [add_assoc, (hd (r + 1) h).1, (hd (r + 1) h).2]
    split_ifs <;> ring
  · have he : q * K + r + 1 = (q + 1) * K := by rw [add_assoc, h]; ring
    rw [he, Nat.mul_div_cancel _ hK, Nat.mul_mod_left]
    rcases Nat.even_or_odd' q with ⟨i, rfl | rfl⟩
    · have h1 : ¬Even (2 * i + 1) := by simp
      rw [ite_eq_right h1, ite_eq_left (even_two_mul i), ite_eq_left (even_two_mul i),
        show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega]
    · have h1 : ¬Even (2 * i + 1) := by simp
      have h2 : Even (2 * i + 1 + 1) := ⟨i + 1, by ring⟩
      rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right h1,
        show (2 * i + 1 + 1) / 2 = i + 1 by omega, show (2 * i + 1) / 2 = i by omega, ← h]
      ring

theorem shift_period {K : ℕ} (hK : 0 < K) (m : ℕ) : shift K (2 * m * K) = m * K := by
  rw [shift, Nat.mul_div_cancel _ hK, ite_eq_left (even_two_mul m),
    show 2 * m / 2 = m by omega, add_zero]

theorem shift_zero (K : ℕ) : shift K 0 = 0 := by simp [shift]

/-- The site of the lattice at position `y`, `z` of layer `k`, when the ring is
folded onto the cell with number `c`. -/
def point (K c k y z : ℕ) : Site :=
  ![y + shift K k - c * K, k - (y + shift K k - c * K), z]

section Chart

variable {n m K : ℕ} [NeZero n] [NeZero (2 * m * K)]

theorem val_add_one (y : ZMod n) : ∃ w : ℤ, ((y + 1).val : ℤ) = y.val + 1 + n * w := by
  have h : ((((y + 1).val : ℤ) - (y.val + 1) : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  exact ⟨w, by linarith only [hw]⟩

omit [NeZero n] in
theorem layer_add_one (hK : 0 < K) (k : Fin (2 * m * K)) :
    ∃ w : ℤ, (((k + 1 : Fin (2 * m * K)) : ℕ) : ℤ) = k + 1 - 2 * (m * K) * w ∧
      (shift K (k + 1 : Fin (2 * m * K)) : ℤ) = shift K ((k : ℕ) + 1) - m * K * w := by
  have h1 : 1 < 2 * m * K := by
    have : 0 < 2 * m * K := NeZero.pos _
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at this
    · nlinarith only [hm, hK]
  have hv : ((k + 1 : Fin (2 * m * K)) : ℕ) = ((k : ℕ) + 1) % (2 * m * K) := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt k.2) with h | h
  · refine ⟨0, ?_, ?_⟩ <;> rw [hv, Nat.mod_eq_of_lt h] <;> push_cast <;> ring
  · have he : (k : ℕ) + 1 = 2 * m * K := h
    refine ⟨1, ?_, ?_⟩
    · rw [hv, he, Nat.mod_self]
      have : ((k : ℕ) : ℤ) + 1 = 2 * m * K := by exact_mod_cast he
      rw [this]
      push_cast
      ring
    · rw [hv, he, Nat.mod_self, shift_zero, shift_period hK]
      push_cast
      ring

/-- The map from layers and positions to the skew quotient. -/
def place (n m K c : ℕ) (x : Fin (2 * m * K) × (ZMod n × ZMod (2 * m * K))) :
    ZMod (m * K) × ZMod (2 * n) × ZMod (2 * m * K) :=
  skewMap n (m * K) (2 * m * K) (point K c x.1 x.2.1.val x.2.2.val)

omit [NeZero n] [NeZero (2 * m * K)] in
theorem skewMap_eq {h M : ℕ} {x y : Site} (h0 : (h : ℤ) ∣ x 0 - y 0)
    (h1 : (2 * n : ℤ) ∣ (x 0 - x 1) - (y 0 - y 1)) (h2 : (M : ℤ) ∣ x 2 - y 2) :
    skewMap n h M x = skewMap n h M y := by
  have e0 : ((x 0 : ℤ) : ZMod h) = y 0 :=
    sub_eq_zero.mp (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h0)
  have e1 : (((x 0 - x 1 : ℤ)) : ZMod (2 * n)) = ((y 0 - y 1 : ℤ) : ZMod (2 * n)) :=
    sub_eq_zero.mp (by
      rw [← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast h1))
  have e2 : ((x 2 : ℤ) : ZMod M) = y 2 :=
    sub_eq_zero.mp (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2)
  push_cast at e1
  exact Prod.ext e0 (Prod.ext e1 e2)

theorem place_injective (hn : 2 * m * K ∣ n) (c : ℕ) :
    Function.Injective (place n m K c) := by
  rintro ⟨k, y, z⟩ ⟨k', y', z'⟩ h
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := skewMap_eq_zero
    (x := point K c k y.val z.val - point K c k' y'.val z'.val)
    ((AddMonoidHom.map_sub (skewMap n (m * K) (2 * m * K)) _ _).trans (sub_eq_zero.mpr h))
  obtain ⟨a, ha⟩ := hn
  simp only [point, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hu hv hw
  have ha' : (n : ℤ) = 2 * m * K * a := by exact_mod_cast ha
  push_cast at hu hv hw
  have hk : (k : ℕ) = k' := by
    have hd : ((2 * m * K : ℕ) : ℤ) ∣ (k : ℤ) - k' := ⟨u - 2 * a * v, by
      push_cast
      linear_combination 2 * hu - hv - 2 * v * ha'⟩
    have h1 := k.2
    have h2 := k'.2
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega
  obtain rfl : k = k' := Fin.ext hk
  have hy : y = y' := by
    have hd : (n : ℤ) ∣ (y.val : ℤ) - y'.val := ⟨v, by linarith only [hv]⟩
    have h1 := ZMod.val_lt y
    have h2 := ZMod.val_lt y'
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
    exact ZMod.val_injective n (by omega)
  have hz : z = z' := by
    have hd : ((2 * m * K : ℕ) : ℤ) ∣ (z.val : ℤ) - z'.val := ⟨w, by push_cast; exact hw⟩
    have h1 := ZMod.val_lt z
    have h2 := ZMod.val_lt z'
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
    exact ZMod.val_injective _ (by omega)
  rw [hy, hz]

variable [NeZero (m * K)]

/-- The chart of the skew quotient by folded diagonal layers. -/
def skewChart (hn : 2 * m * K ∣ n) (c : ℕ) :
    Fin (2 * m * K) × (ZMod n × ZMod (2 * m * K)) ≃
      ZMod (m * K) × ZMod (2 * n) × ZMod (2 * m * K) :=
  Equiv.ofBijective (place n m K c) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨place_injective hn c, by
      simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
      ring⟩)

end Chart

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
