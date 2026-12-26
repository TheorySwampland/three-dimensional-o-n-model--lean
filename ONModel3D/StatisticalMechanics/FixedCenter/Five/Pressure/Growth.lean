module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure.Scale
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Plane

/-! Change of variables in the field and anisotropy inequalities of moderate.md,
section 六. The elementary estimates apply to the unscaled functions throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure

open Set
open Moderate.Variance (gauge)

private theorem deriv_rescale {f : ℝ → ℝ} {d x y : ℝ} (hf : HasDerivAt f y (x / d)) :
    HasDerivAt (fun t => f (t / d)) (y / d) x := by
  simpa [Function.comp_def, div_eq_mul_inv] using hf.comp x ((hasDerivAt_id x).div_const d)

/-- Growth at zero anisotropy, with `u` the terminal scale. -/
theorem excess_field {M A A' S : ℝ → ℝ} {n K h₀ h u ε : ℝ} (hn : 0 ≤ n) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hh₀ : 0 < h₀) (hh : h₀ ≤ h) (hh1 : h ≤ 1) (hu : 0 < u) (hu1 : u ≤ 1)
    (hM : Continuous M) (hMm : Monotone M) (hM0 : ∀ t ∈ Icc h₀ h, 0 ≤ M t)
    (hA : ∀ t, HasDerivAt A (A' t) t)
    (hA' : ∀ t ∈ Icc h₀ h, |A' t| ≤ n * √(t * M t * S t) / t)
    (hlow : ∀ t ∈ Icc h₀ h, M t ^ 4 ≤ A t) (hup : ∀ t ∈ Icc h₀ h, A t ≤ M t ^ 2)
    (hv : ∀ t ∈ Icc h₀ h, ∀ v : ℝ, 0 < v → v ≤ u → v ^ Q = t * M t → v ^ 2 ≤ 4 * M t →
      t * M t * S t ≤ K * gauge v (M t) + ε)
    (hhu : u ^ Q = h * M h) (hst : M h₀ ≤ u ^ 2)
    (hεu : n * √ε * Real.log (1 / (scale u * h₀)) ≤ u ^ 4) :
    A h ≤ (2 + 8 * n * √K) * (1 + 2 * (2 + 8 * n * √K)) * u ^ 4 := by
  let d := scale u
  have hd : 0 < d := scale_pos hu
  have hd1 : d ≤ 1 := scale_le hu hu1
  have h0 : 0 < h := hh₀.trans_le hh
  have hi (t : ℝ) (ht : t ∈ Icc (d * h₀) (d * h)) : t / d ∈ Icc h₀ h := by
    rw [mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd, mul_comm h₀, mul_comm h]
    exact ht
  have h1 : d * h ≤ 1 := (mul_le_of_le_one_left h0.le hd1).trans hh1
  have he (x : ℝ) : d * x / d = x := mul_div_cancel_left₀ _ hd.ne'
  have key := Moderate.Pressure.excess_field (M := fun t => M (t / d))
    (A := fun t => A (t / d)) (A' := fun t => A' (t / d) / d) (S := fun t => S (t / d) / d)
    hn hK hε (mul_pos hd hh₀) (mul_le_mul_of_nonneg_left hh hd.le) h1 hu le_rfl
    (hM.comp (continuous_id.div_const d)) (fun _ _ ht => hMm (div_le_div_of_nonneg_right ht hd.le))
    (fun t ht => hM0 _ (hi t ht)) (fun t => deriv_rescale (hA (t / d)))
    (fun t ht => by
      rw [abs_div, abs_of_pos hd]
      refine (div_le_div_of_nonneg_right (hA' _ (hi t ht)) hd.le).trans_eq ?_
      rw [show t / d * M (t / d) * S (t / d) = t * M (t / d) * (S (t / d) / d) by ring,
        div_div, div_mul_cancel₀ _ hd.ne'])
    (fun t ht => hlow _ (hi t ht)) (fun t ht => hup _ (hi t ht))
    (fun t ht v hv0 hvu hvt hvm => by
      obtain ⟨w, hw, hwv, hwt, hwg⟩ := field_scale (h := t / d) (m := M (t / d)) hu hv0 hvu
        (hvt.trans (by rw [← mul_assoc, mul_div_cancel₀ _ hd.ne']))
      have hwm := (pow_le_pow_left₀ hw.le hwv 2).trans hvm
      rw [show t * M (t / d) * (S (t / d) / d) = t / d * M (t / d) * S (t / d) by ring]
      exact (hv _ (hi t ht) w hw (hwv.trans hvu) hwt hwm).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left hwg hK) _))
    (by rw [he, ← scale_cost hu, hhu, mul_assoc]) (by rw [he]; exact hst) hεu
  rwa [he] at key

/-- Growth on the anisotropy interval at a fixed field. -/
theorem excess_plane {m m' D D' S : ℝ → ℝ} {n K C u h c : ℝ} (hn : 0 ≤ n) (hK : 0 ≤ K)
    (hu : 0 < u) (hC : 0 ≤ C) (hh : 0 < h) (hhu : h ≤ u ^ (Q - 2)) (hc1 : c ≤ 1)
    (hcn : 4 * n * (2 + K * ((C + 1) * Real.exp (n * K) + 1)) * c ≤ 1)
    (hm : ∀ s, HasDerivAt m (m' s) s) (hD : ∀ s, HasDerivAt D (D' s) s)
    (hS0 : ∀ s, 0 ≤ S s) (hD' : ∀ s ∈ Icc 0 (c * u ^ (Q - 4)), D' s ≤ n * S s)
    (hm' : ∀ s ∈ Icc 0 (c * u ^ (Q - 4)), h * |m' s| ≤ n * √(h * m s * S s))
    (hS : ∀ s ∈ Icc 0 (c * u ^ (Q - 4)), u ^ 2 ≤ 2 * m s → u ^ Q ≤ 2 * (h * m s) →
      u ^ (Q - 4) * S s ≤ K * (u ^ 4 + D s))
    (h0 : h * m 0 = u ^ Q ∧ D 0 ≤ C * u ^ 4 ∨
      h = u ^ (Q - 2) ∧ m 0 ≤ u ^ 2 ∧
        ∀ s ∈ Icc 0 (c * u ^ (Q - 4)), m s ≤ u ^ 2 → D s ≤ C * u ^ 4) :
    ∀ s ∈ Icc 0 (c * u ^ (Q - 4)), D s ≤ (C + 1) * Real.exp (n * K) * u ^ 4 := by
  let d := scale u
  have hd : 0 < d := scale_pos hu
  have hd2 : d * u ^ (Q - 2) = u ^ 21 := scale_field hu
  have hd4 : d * u ^ (Q - 4) = u ^ 19 := scale_plane hu
  have hd0 : d * u ^ Q = u ^ 23 := scale_cost hu
  have hi (s : ℝ) (hs : s ∈ Icc 0 (c * u ^ 19)) : s / d ∈ Icc 0 (c * u ^ (Q - 4)) := by
    refine ⟨div_nonneg hs.1 hd.le, (div_le_iff₀ hd).mpr ?_⟩
    rw [mul_assoc, mul_comm _ d, hd4]
    exact hs.2
  have h1 : d * h ≤ u ^ 21 := (mul_le_mul_of_nonneg_left hhu hd.le).trans_eq hd2
  have key := Moderate.Pressure.excess_plane (m := fun s => m (s / d))
    (m' := fun s => m' (s / d) / d) (D := fun s => D (s / d))
    (D' := fun s => D' (s / d) / d) (S := fun s => S (s / d) / d)
    hn hK hu hC (mul_pos hd hh) h1 hc1 hcn
    (fun s => deriv_rescale (hm (s / d))) (fun s => deriv_rescale (hD (s / d)))
    (fun s => div_nonneg (hS0 _) hd.le)
    (fun s hs => by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hD' _ (hi s hs)) hd.le)
    (fun s hs => by
      rw [abs_div, abs_of_pos hd,
        show d * h * (|m' (s / d)| / d) = h * |m' (s / d)| by field_simp,
        show d * h * m (s / d) * (S (s / d) / d) = h * m (s / d) * S (s / d) by field_simp]
      exact hm' _ (hi s hs))
    (fun s hs hm2 hmQ => by
      rw [← hd4, show d * u ^ (Q - 4) * (S (s / d) / d) = u ^ (Q - 4) * S (s / d) by field_simp]
      refine hS _ (hi s hs) hm2 (le_of_mul_le_mul_left ?_ hd)
      rw [hd0, mul_left_comm, ← mul_assoc d]
      exact hmQ)
    (by
      rw [zero_div]
      rcases h0 with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
      · exact .inl ⟨by rw [mul_assoc, h2, hd0], h3⟩
      · exact .inr ⟨by rw [h2, hd2], h3, fun s hs => h4 _ (hi s hs)⟩)
  intro s hs
  have h2 : d * s ≤ c * u ^ 19 := by
    rw [← hd4, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left hs.2 hd.le
  simpa only [mul_div_cancel_left₀ _ hd.ne'] using key (d * s) ⟨mul_nonneg hd.le hs.1, h2⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure
end
