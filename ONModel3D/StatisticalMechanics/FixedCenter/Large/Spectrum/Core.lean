module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Main

/-! The average curvature of the alternating table over all positions of an
inner cube, center/frequency.md, equation (7). The mixed term of the two
kinds of layers and the high transverse frequencies are errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Filter PhaseDiagram
open Angle (cube core)
open Fold (period)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {P m d L L' K q : ℕ}

/-- The errors of the leading term per unit of the coupling. -/
def coarse (w q L L' K : ℕ) (ρ : ℝ) : ℝ :=
  q * (8 * w^3 * (1 / K + 1 / L + 1 / L') + 8 * w^2) + w^3 * (2 * Real.sqrt ρ + ρ)

theorem average_variation (hP0 : 0 < P) (hK : 0 < K) (hL : 0 < L) (hL' : 0 < L')
    (hP : period L L' K ∣ P) (hq : 0 < q) (k : Fin 3) (hk : k = 0 ∨ k = 1) :
    average P (fun x => variation (Equiv.swap 0 1 k) 2 q
      (window (core m d) (part L L' K k) x) / q) ≤
        q * (4 * (width m d)^3 * (1 / K + 1 / L + 1 / L') + 4 * (width m d)^2) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  let X : ℝ := 4 * (width m d)^3 * (1 / K + 1 / L + 1 / L') + 4 * (width m d)^2
  have hX : 0 ≤ X := by positivity
  have he : average P (fun x => variation (Equiv.swap 0 1 k) 2 q
      (window (core m d) (part L L' K k) x) / q) =
      (∑ h ∈ Finset.range q, (average P (fun x => energy (move
          (Pi.single (Equiv.swap 0 1 k) ((h+1 : ℕ) : ℤ))
            (window (core m d) (part L L' K k) x) - window (core m d) (part L L' K k) x)) +
        average P (fun x => energy (move (Pi.single 2 ((h+1 : ℕ) : ℤ))
          (window (core m d) (part L L' K k) x) - window (core m d) (part L L' K k) x)))) / q := by
    simp only [div_eq_inv_mul]
    rw [average_mul]
    congr 1
    unfold variation
    rw [average_sum]
    exact Finset.sum_congr rfl fun h _ => average_add _ _
  rw [he,div_le_iff₀ hq']
  have hs : ∀ h ∈ Finset.range q, _ ≤ (q:ℝ) * X := fun h hh =>
    (average_transverse (m := m) (d := d) hP0 hK hL hL' hP k hk (h+1)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hh) hX)
  refine (Finset.sum_le_card_nsmul _ _ _ hs).trans_eq ?_
  rw [Finset.card_range,nsmul_eq_mul]
  ring

theorem average_mixed (hn : Nonnegative β i j) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (h : i ≠ j) (hP0 : 0 < P) (hK : 0 < K) (hL : 0 < L)
    (hP : period L L' K ∣ P) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : L * (4 * (width m d)^3 / K + 2 * (width m d)^2) ≤ ρ * (width m d)^3) :
    average P (fun x => 2 * form β i j (lift 0 (window (core m d) (part L L' K 0) x))
      (lift 1 (window (core m d) (part L L' K 1) x))) ≤
        β * ((width m d)^3 * (2 * Real.sqrt ρ + ρ)) := by
  let B := core m d
  let u (x : Site) := window B (part L L' K 0) x
  let v (x : Site) := window B (part L L' K 1) x
  let y : Site := Pi.single 0 (L : ℤ)
  let r (x : Site) := move y (u x) - u x
  let s (x : Site) := move y (v x) + v x
  let μ := Real.sqrt ρ
  let w : ℝ := (width m d)^3
  have hw : 0 ≤ w := by positivity
  have hμ : 0 < μ := Real.sqrt_pos.mpr hρ
  have hμ2 : μ^2 = ρ := Real.sq_sqrt hρ.le
  have hB (x : Site) : energy (u x) + energy (v x) = w := by
    have h1 := view_energy (L := L) (L' := L') (K := K) B x
    rw [card_core] at h1
    push_cast at h1
    exact h1
  have hp (x : Site) : 2 * form β i j (lift 0 (u x)) (lift 1 (v x)) ≤
      β * ((μ * w + (energy (r x) + energy (s x)) / μ) / 2 +
        (energy (r x) + energy (s x)) / 2) := by
    have h1 := abs_mixed_le hn hβ hz h y (u x) (v x)
    have h2 := le_abs_self (form β i j (lift 0 (u x)) (lift 1 (v x)))
    have h3 := two_mul_size_le (u x) (s x) hμ
    have h4 := two_mul_size_le (v x) (r x) hμ
    have h5 := two_mul_size_le (r x) (s x) one_pos
    have h6 : size (u x) * size (s x) + size (r x) * size (v x) + size (r x) * size (s x) ≤
        (μ * w + (energy (r x) + energy (s x)) / μ) / 2 + (energy (r x) + energy (s x)) / 2 := by
      rw [← hB x]
      rw [one_mul,div_one] at h5
      have h7 : (energy (r x) + energy (s x)) / μ = energy (r x) / μ + energy (s x) / μ :=
        add_div _ _ _
      rw [h7]
      linarith only [h3,h4,h5]
    linarith only [h1,h2,mul_le_mul_of_nonneg_left h6 hβ.le]
  have ha := average_along (m := m) (d := d) hP0 hK hP L
  have hb := average_reverse (m := m) (d := d) hP0 hK hL hP
  have hrs : average P (fun x => energy (r x) + energy (s x)) ≤ 2 * (ρ * w) := by
    rw [average_add]
    exact (add_le_add (ha.trans hr) (hb.trans hr)).trans_eq (two_mul _).symm
  refine (average_mono hp).trans ?_
  have he : (fun x => β * ((μ * w + (energy (r x) + energy (s x)) / μ) / 2 +
      (energy (r x) + energy (s x)) / 2)) = fun x => β * μ * w / 2 +
        β * (1 / (2*μ) + 1/2) * (energy (r x) + energy (s x)) := by
    funext x
    field_simp
    ring
  rw [he,average_add,average_const hP0,average_mul]
  have hc : 0 ≤ β * (1 / (2*μ) + 1/2) := by positivity
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hrs hc) _).trans ?_
  have hf : β * μ * w / 2 + β * (1 / (2*μ) + 1/2) * (2 * (ρ * w)) =
      β * (w * (3/2 * μ + ρ)) := by
    rw [← hμ2]
    field_simp
    ring
  rw [hf]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hw) hβ.le
  linarith only [hμ]

theorem average_view (hn : Nonnegative β i j) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (h : i ≠ j) (hP0 : 0 < P) (hK : 0 < K) (hL : 0 < L)
    (hL' : 0 < L') (hP : period L L' K ∣ P) (hq : 2 ≤ q) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : L * (4 * (width m d)^3 / K + 2 * (width m d)^2) ≤ ρ * (width m d)^3)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z : ℕ × ℕ in atTop,
      average P (fun x => form β i j (view (core m d) L L' K x) (view (core m d) L L' K x)) ≤
        stiffness β i j (side z.1) (side z.2) q * (width m d)^3 +
          β * coarse (width m d) q L L' K ρ + ε := by
  let B := core m d
  let u (x : Site) := window B (part L L' K 0) x
  let v (x : Site) := window B (part L L' K 1) x
  have h1 : ∀ᶠ z : ℕ × ℕ in atTop, ∀ x ∈ cube P, _ :=
    (Finset.eventually_all _).mpr fun x _ => time_bound hn hβ hz h hq (u x) (half_pos hε)
  have h2 : ∀ᶠ z : ℕ × ℕ in atTop, ∀ x ∈ cube P, _ :=
    (Finset.eventually_all _).mpr fun x _ => side_bound hn hβ hz h hq (v x) (half_pos hε)
  filter_upwards [h1,h2] with z h1 h2
  let S := stiffness β i j (side z.1) (side z.2) q
  have hB (x : Site) : energy (u x) + energy (v x) = (width m d)^3 := by
    have h1 := view_energy (L := L) (L' := L') (K := K) B x
    rw [card_core] at h1
    push_cast at h1
    exact h1
  have hp : average P (fun x => form β i j (view B L L' K x) (view B L L' K x)) ≤
      average P (fun x => (S * (width m d)^3 + ε + β * (variation 1 2 q (u x) / q)) +
        (β * (variation 0 2 q (v x) / q) +
          2 * form β i j (lift 0 (u x)) (lift 1 (v x)))) := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => ?_) (by positivity)
    have he : form β i j (view B L L' K x) (view B L L' K x) =
        form β i j (lift 0 (u x)) (lift 0 (u x)) + form β i j (lift 1 (v x)) (lift 1 (v x)) +
          2 * form β i j (lift 0 (u x)) (lift 1 (v x)) := by
      change form β i j (lift 0 (u x) + lift 1 (v x)) (lift 0 (u x) + lift 1 (v x)) = _
      simp only [map_add,LinearMap.add_apply]
      rw [form_symm (lift 1 (v x)) (lift 0 (u x))]
      ring
    have e1 := h1 x hx
    have e2 := h2 x hx
    have e3 : S * energy (u x) + S * energy (v x) = S * (width m d)^3 := by rw [← hB x]; ring
    rw [he]
    linarith only [e1,e2,e3]
  have a1 := average_variation (m := m) (d := d) hP0 hK hL hL' hP (by omega : 0 < q) 0 (Or.inl rfl)
  have a2 := average_variation (m := m) (d := d) hP0 hK hL hL' hP (by omega : 0 < q) 1 (Or.inr rfl)
  rw [Equiv.swap_apply_left] at a1
  rw [Equiv.swap_apply_right] at a2
  have a3 := average_mixed hn hβ hz h hP0 hK hL hP hρ hr
  have hav : average P (fun x => (S * (width m d)^3 + ε + β * (variation 1 2 q (u x) / q)) +
        (β * (variation 0 2 q (v x) / q) + 2 * form β i j (lift 0 (u x)) (lift 1 (v x)))) =
      (S * (width m d)^3 + ε + β * average P (fun x => variation 1 2 q (u x) / q)) +
        (β * average P (fun x => variation 0 2 q (v x) / q) +
          average P (fun x => 2 * form β i j (lift 0 (u x)) (lift 1 (v x)))) := by
    rw [average_add,average_add (fun _ => S * (width m d)^3 + ε),average_const hP0,average_mul,
      average_add (fun x => β * (variation 0 2 q (v x) / q)),average_mul]
  rw [hav] at hp
  have b1 := mul_le_mul_of_nonneg_left a1 hβ.le
  have b2 := mul_le_mul_of_nonneg_left a2 hβ.le
  unfold coarse
  refine hp.trans ((add_le_add (add_le_add_right b1 _) (add_le_add b2 a3)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
