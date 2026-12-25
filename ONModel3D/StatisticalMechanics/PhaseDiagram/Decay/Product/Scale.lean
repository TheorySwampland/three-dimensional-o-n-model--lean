module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Flat

/-! The lower bound for the second charge at a radius of growth from a wide
record, non-gaussianity/reconnect/product.md, (3), with box sums instead of
axial values of the first charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open Filter MeasureTheory
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.Critical (slidingConstant slidingConstant_pos)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The numerical part of the comparison. -/
theorem solve {R S gR gS bR bS yR yS A W δ c l K k σ C : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hgR : 0 < gR) (hgS : 0 < gS) (hbR : 0 < bR) (hbS : 0 ≤ bS) (hyR : 0 < yR) (hyS : 0 ≤ yS)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hK : 0 < K) (hk : 0 < k) (hl : 0 < l) (hσ : 0 < σ)
    (hW : δ ^ 3 * S ^ 3 ≤ W) (hAR : A ≤ l ^ 3 * R ^ 3)
    (hmain : W * ((gS / 2) ^ 4 * (c * (R ^ 6 * bR * gR)) ^ 2) ≤
      16 * A ^ 3 * (K * gR) ^ 2 * (44 * K ^ 3 * (bR * gR) * (σ * l ^ 2 * yR)) *
        (2 * bS * (k * gS) * (63 * (S ^ 3 * gS))))
    (h1 : R ^ 3 * gR ≤ C * yR) (h2 : yS ≤ 63 * (S ^ 3 * gS)) :
    δ ^ 3 * c ^ 2 * (yS ^ 2 * R ^ 6 * bR) ≤
      16 * 63 ^ 2 * (16 * l ^ 11 * K ^ 5 * 44 * σ * 2 * k * 63 * C) * (yR ^ 2 * S ^ 6 * bS) := by
  have a1 : δ ^ 3 * S ^ 3 * ((gS / 2) ^ 4 * (c * (R ^ 6 * bR * gR)) ^ 2) ≤
      16 * (l ^ 3 * R ^ 3) ^ 3 * (K * gR) ^ 2 * (44 * K ^ 3 * (bR * gR) * (σ * l ^ 2 * yR)) *
        (2 * bS * (k * gS) * (63 * (S ^ 3 * gS))) :=
    (mul_le_mul_of_nonneg_right hW (by positivity)).trans (hmain.trans (by gcongr))
  have hP : 0 < S ^ 3 * gS ^ 2 * R ^ 9 * gR ^ 2 * bR := by positivity
  have a2 : δ ^ 3 * c ^ 2 * (gS ^ 2 * R ^ 3 * bR) ≤
      16 * (16 * l ^ 11 * K ^ 5 * 44 * σ * 2 * k * 63) * (gR * yR * bS) := by
    refine le_of_mul_le_mul_left ?_ hP
    linarith only [a1]
  have a3 : δ ^ 3 * c ^ 2 * (gS ^ 2 * R ^ 6 * bR) ≤
      16 * (16 * l ^ 11 * K ^ 5 * 44 * σ * 2 * k * 63 * C) * (yR ^ 2 * bS) := by
    have b1 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ R ^ 3 by positivity)
    have b2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 16 * (16 * l ^ 11 * K ^ 5 * 44 * σ * 2 * k * 63) * (yR * bS) by positivity)
    linarith only [b1, b2]
  have a4 : yS ^ 2 ≤ 63 ^ 2 * (S ^ 6 * gS ^ 2) :=
    (pow_le_pow_left₀ hyS h2 2).trans_eq (by ring)
  have b1 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ δ ^ 3 * c ^ 2 * (R ^ 6 * bR) by positivity)
  have b2 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 63 ^ 2 * S ^ 6 by positivity)
  linarith only [b1, b2]

/-- The two-scale lower bound between a wide record `R` and a larger radius
`8 * m` at which the box sum grows by a factor three. -/
theorem double_scale (hij : i ≠ j) (hN : N.val ≤ 4) (h : BoundaryState β ν) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {C₀ : ℝ} (hA : Tensor.Average i j ν ρ C₀) : ∃ (κ Λ : ℝ) (R₀ : ℕ), 0 < κ ∧ 1 ≤ R₀ ∧
      ∀ R m : ℕ, R₀ ≤ R → Λ * R ≤ (8 * m : ℕ) → IsRecord (double i j ν) ρ C₀ R →
        3 * bulk i j ν (8 * m) ≤ bulk i j ν (2 * (8 * m)) →
          κ * (bulk i j ν (8 * m) ^ 2 * (R : ℝ) ^ 6 * double i j ν R) ≤
            bulk i j ν R ^ 2 * ((8 * m : ℕ) : ℝ) ^ 6 * double i j ν (8 * m) := by
  obtain ⟨a, c, L, ha, hc, hT⟩ := hA
  obtain ⟨R₁, hT⟩ := eventually_atTop.mp hT
  obtain ⟨K, R₂, hK, hR₂, hsh⟩ := shell_bound hij h hρ C₀ ha L
  obtain ⟨k, hk, hdb⟩ := axial_doubling hij h
  obtain ⟨C, hC, hax⟩ := axial_le_bulk hij h
  obtain ⟨δ₀, hδ₀, hδ₁, hnear⟩ := Axis.charge_near k
  let δ := δ₀ / 4
  have hδ : 0 < δ := by positivity
  have hσ := slidingConstant_pos
  let l : ℝ := 2 * L + 1
  have hl : 0 < l := by positivity
  let Z : ℝ := 16 * 63 ^ 2 * (16 * l ^ 11 * K ^ 5 * 44 * slidingConstant * 2 * k * 63 * C)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hZ : 0 < Z := by positivity
  refine ⟨δ ^ 3 * c ^ 2 / Z, L / δ, max R₁ R₂, by positivity, hR₂.trans (le_max_right _ _),
    fun R m hR hS hrec hf => ?_⟩
  have hR1 : 1 ≤ R := hR₂.trans ((le_max_right _ _).trans hR)
  obtain ⟨hu, hAA⟩ := hsh R ((le_max_right _ _).trans hR) hrec
  have ht := hT R ((le_max_left _ _).trans hR) hrec
  have hm : 1 ≤ m := by
    by_contra hm
    have hm : m = 0 := by omega
    subst hm
    have := bulk_pos hij h 0
    simp only [mul_zero] at hf
    linarith only [hf, this]
  let S := 8 * m
  have hS0 : (0 : ℝ) < S := by exact_mod_cast (show 0 < 8 * m by omega)
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR1
  have hLR : (L : ℝ) * R ≤ δ * S := by
    have := mul_le_mul_of_nonneg_left hS hδ.le
    have he : δ * (L / δ * R) = L * R := by field_simp
    rwa [he] at this
  let n := ⌊δ * S⌋₊
  have hn : (n : ℝ) ≤ δ * S := Nat.floor_le (by positivity)
  have hn' : δ * S < n + 1 := Nat.lt_floor_add_one _
  have hδS : δ * S ≤ S / 4 := by
    have := mul_le_mul_of_nonneg_right (show δ ≤ 1 / 4 by unfold δ; linarith) hS0.le
    linarith only [this]
  have hn2 : n ≤ 2 * m := by
    have h1 : (n : ℝ) ≤ (2 * m : ℕ) := by
      refine hn.trans (hδS.trans_eq ?_)
      unfold S
      push_cast
      ring
    exact_mod_cast h1
  have hgm := hdb m hm hf
  have hgS := axial_pos hij h (show 1 ≤ S by omega)
  have hgR := axial_pos hij h hR1
  have hbR : 0 < double i j ν R := (Growth.profile h hij).double_pos R
  have hbS := double_nonneg (i := i) (j := j) (ν := ν) S
  have hyS := bulk_le_axial (i := i) (j := j) h (show 1 ≤ 8 * m by omega) hf
  have hq (x : Site) (hx : ‖x - axis S‖ ≤ δ₀ * S) : axial i j ν S / 2 ≤ charge i j 1 ν x := by
    have h1 := hnear h hij (.inl rfl) S x (by
      rw [show S / 8 = m by unfold S; omega]
      exact hgm) hx
    have h2 := (abs_le.mp h1).1
    change -(axial i j ν S / 2) ≤ _ - axial i j ν S at h2
    linarith only [h2]
  have hcw (w : Site) (hw : w ∈ cube S n) : ‖w - axis S‖ ≤ δ * S := by
    rw [← Growth.radius_cast]
    exact (Nat.cast_le.mpr (mem_cube.mp hw)).trans hn
  have hshu (u : Site) (hu : u ∈ Tensor.shell a L R) : radius u ≤ L * R :=
    mem_box.mp (Finset.mem_filter.mp hu).1
  have key := two_scale hij hN h (A := Tensor.shell a L R) (W := cube S n)
    (q := axial i j ν S / 2) (a := K * axial i j ν R)
    (t := c * ((R : ℝ) ^ 6 * double i j ν R * axial i j ν R))
    (bA := 44 * K ^ 3 * (double i j ν R * axial i j ν R)) (bW := 2 * double i j ν S * (k * axial i j ν S))
    (yA := slidingConstant * l ^ 2 * bulk i j ν R) (yW := 63 * ((S : ℝ) ^ 3 * axial i j ν S))
    (by positivity) (by positivity) (by positivity) (cube_nonempty _ _) (by positivity)
    (by positivity)
    (fun u hu w hw => by
      refine hq _ ?_
      have h1 : w - u - axis S = (w - axis S) - u := by abel
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      have h2 := hcw w hw
      have h3 : ‖u‖ ≤ L * R := by
        rw [← Growth.radius_cast]
        exact_mod_cast hshu u hu
      have h4 : 2 * (δ * S) ≤ δ₀ * S := by
        have : 0 ≤ δ₀ * S := by positivity
        unfold δ
        linarith only [this]
      linarith only [h2, h3, h4, hLR])
    (fun w hw => hq w ((hcw w hw).trans (mul_le_mul_of_nonneg_right
      (by unfold δ; linarith only [hδ₀]) hS0.le)))
    hu hAA
    (fun u hu v hv => (triple_cube hij h hn2 hu hv).trans
      (mul_le_mul_of_nonneg_left hgm (by positivity)))
    (fun u hu => by
      have h1 : ∑ v ∈ Tensor.shell a L R, charge i j 1 ν (v - u) ≤
          bulk i j ν ((2 * L + 1) * R) := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
          (sum_diff_le h i j (A := Tensor.shell a L R) (w := u) fun v hv => ?_)
        · rw [← neg_sub, Axis.charge_neg h hij (.inl rfl)]
        · have h2 := Growth.radius_add u (-v)
          rw [← sub_eq_add_neg, Growth.radius_neg] at h2
          have h3 := hshu u hu
          have h4 := hshu v hv
          calc radius (u - v) ≤ L * R + L * R := h2.trans (add_le_add h3 h4)
            _ ≤ (2 * L + 1) * R := by ring_nf; omega
      have h2 := bulk_scale h i j hR1 (Nat.le_mul_of_pos_left R (show 0 < 2 * L + 1 by omega))
      refine h1.trans ?_
      rw [div_le_iff₀ (by positivity)] at h2
      refine h2.trans_eq ?_
      push_cast
      unfold l
      field_simp)
    (fun u hu => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
        ((sum_diff_le h i j (A := cube S n) (w := u) (m := S) fun v hv => ?_).trans hyS)
      · rw [← neg_sub, Axis.charge_neg h hij (.inl rfl)]
      · have h2 := Growth.radius_add (u - axis S) (-(v - axis S))
        rw [Growth.radius_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at h2
        have h3 := mem_cube.mp hu
        have h4 := mem_cube.mp hv
        unfold S at *
        omega)
    ht
  have hfin := solve (S := S) (W := (cube S n).card) (δ := δ) (l := l) hR0 hS0 hgR hgS hbR hbS
    (bulk_pos hij h R) (bulk_pos hij h S).le (Nat.cast_nonneg _) hδ hK0 hk0 hl hσ
    (by
      rw [card_cube, ← mul_pow]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by
        have := Nat.cast_nonneg (α := ℝ) n
        linarith only [hn', this]) 3)
    (by
      rw [← mul_pow]
      have h1 : (Tensor.shell a L R).card ≤ (box (L * R)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [card_box] at h1
      refine (Nat.cast_le (α := ℝ).mpr h1).trans ?_
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
      unfold l
      linarith only [this])
    key (hax R) hyS
  rw [div_mul_eq_mul_div, div_le_iff₀ hZ]
  refine hfin.trans_eq ?_
  unfold Z
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
