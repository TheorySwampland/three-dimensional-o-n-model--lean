module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.VolumeSum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Column.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Size
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Result

/-! The mean volume of the sites whose dyadic rings lose half of their mass to a complete bridge. In a panel of a record scale it is a power of the relative size of the ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Threshold QFTInfra.Foundation
open Budget (dyadicLog IsRecord)
open Critical (slidingConstant slidingConstant_pos mem_box_norm)
open Prediction (observedSites mem_observedSites region mem_region)
open Relative (Pristine points)
open Relative.Probe (frame)
open scoped Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {q : ↥Λ → ℝ} {o : Site}
  {i v : ℕ} {x : ↥Λ}

local notation "G" => freeGraph betaChi_pos.le Λ

/-- The axial two point function decays by a power between any two radii. -/
theorem axial_power (hν : IsFreeBoundaryState betaChi ν) : ∃ c : ℝ, 0 < c ∧ ∀ r R : ℕ, 0 < r → r ≤ R →
    axial ν R ≤ 2 * ((r:ℝ)/R)^c * axial ν r := by
  obtain ⟨B,hB,h⟩ := Qualification.fixed_axial_drop hν (by norm_num : (0:ℝ) < 2)
  obtain ⟨k,hk,hBk⟩ : ∃ k : ℕ, 0 < k ∧ B ≤ 2^k :=
    ⟨B+1,by omega,(Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hstep (n r : ℕ) (hr : 0 < r) : (2:ℝ)^n * axial ν ((2^k)^n*r) ≤ axial ν r := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ := h ((2^k)^n*r) (by positivity)
      have h₂ : axial ν ((2^k)^(n+1)*r) ≤ axial ν (B*((2^k)^n*r)) := by
        refine axial_antitone hν ?_
        calc B*((2^k)^n*r) ≤ 2^k*((2^k)^n*r) := Nat.mul_le_mul_right _ hBk
          _ = (2^k)^(n+1)*r := by ring
      rw [pow_succ]
      have h₃ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₂ zero_le_two).trans h₁)
        (by positivity : (0:ℝ) ≤ 2^n)
      linarith only [h₃,ih]
  refine ⟨1/k,by positivity,fun r R hr hrR => ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  have hb : 1 < 2^k := Nat.one_lt_two_pow hk.ne'
  set n := Nat.log (2^k) (R/r)
  have hd : R/r ≠ 0 := (Nat.div_pos hrR hr).ne'
  have h₁ : (2^k)^n*r ≤ R := (Nat.mul_le_mul_right r (Nat.pow_log_le_self _ hd)).trans (Nat.div_mul_le_self R r)
  have h₂ : (R:ℝ)/r < ((2:ℝ)^k)^(n+1) := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hr)]
    have := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_pow_succ_log_self hb (R/r))
    exact_mod_cast this
  have h₃ : ((R:ℝ)/r)^(1/(k:ℝ)) ≤ 2^(n+1) := by
    refine (Real.rpow_le_rpow (by positivity) h₂.le (by positivity)).trans_eq ?_
    rw [← pow_mul,mul_comm k,pow_mul,← Real.rpow_natCast (_ ^ (n+1)) k,← Real.rpow_mul (by positivity),
      mul_one_div_cancel hk'.ne',Real.rpow_one]
  have hp : 0 < ((R:ℝ)/r)^(1/(k:ℝ)) := by positivity
  have he : ((r:ℝ)/R)^(1/(k:ℝ)) = (((R:ℝ)/r)^(1/(k:ℝ)))⁻¹ := by
    rw [← Real.inv_rpow (by positivity),inv_div]
  have h₄ := (mul_le_mul_of_nonneg_left (axial_antitone hν h₁) (by positivity : (0:ℝ) ≤ 2^n)).trans (hstep n r hr)
  have ha := axial_nonneg hν R
  rw [he,mul_assoc,inv_mul_eq_div,mul_div_assoc',le_div_iff₀ hp]
  calc axial ν R * ((R:ℝ)/r)^(1/(k:ℝ)) ≤ axial ν R * 2^(n+1) := mul_le_mul_of_nonneg_left h₃ ha
    _ = 2 * (2^n * axial ν R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₄ zero_le_two

theorem ring_upper (Λ : Finset Site) (i : ℕ) (x : ↥Λ) : ((ring Λ i x).card:ℝ) ≤ 512*((2:ℝ)^i)^3 := by
  have h := Relative.ball_card (A := (ring Λ i x).image Subtype.val) (x := x.val) (i := i+2) fun y hy => by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [dist_eq_norm]
    refine (mem_ring.mp hz).2.trans_lt ?_
    rw [pow_add]
    have : (0:ℝ) < 2^i := by positivity
    linarith only [this]
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
  refine h.trans_eq ?_
  rw [pow_add]
  ring

theorem ring_lower (h : region x.val (2*2^i) ⊆ Λ) : ((2:ℝ)^i)^3 ≤ ((ring Λ i x).card:ℝ) := by
  have hs : Encounter.cube (fun j => x.val j + 2^i) (2^i) ⊆ (ring Λ i x).image Subtype.val := by
    intro z hz
    have hz' := Encounter.mem_cube.mp hz
    push_cast at hz'
    have hp : (0:ℤ) < 2^i := by positivity
    have hu : ‖z - x.val‖ ≤ 2*(2:ℝ)^i := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      rw [Pi.sub_apply,Int.norm_eq_abs]
      have h₂ := hz' j
      have h₁ : |z j - x.val j| ≤ 2*2^i := by
        rw [abs_le]
        constructor <;> omega
      exact_mod_cast h₁
    have hl : (2:ℝ)^i ≤ ‖z - x.val‖ := by
      refine le_trans ?_ (norm_le_pi_norm (z - x.val) 0)
      rw [Pi.sub_apply,Int.norm_eq_abs]
      have h₂ := hz' 0
      have h₁ : (2:ℤ)^i ≤ |z 0 - x.val 0| := le_trans (by omega) (le_abs_self _)
      exact_mod_cast h₁
    have hm : z ∈ Λ := h (mem_region.mpr (mem_box_norm.mpr (hu.trans_eq (by push_cast; ring))))
    exact Finset.mem_image.mpr ⟨⟨z,hm⟩,mem_ring.mpr ⟨hl,hu⟩,rfl⟩
  have hc := Finset.card_le_card hs
  rw [Encounter.cube_card,Finset.card_image_of_injective _ Subtype.val_injective] at hc
  exact_mod_cast hc

/-- The legs into a ring inside an intact block. -/
theorem ring_mass (hν : IsFreeBoundaryState betaChi ν) {D : Finset ↥Λ} (hp : Pristine ν q D)
    (hx : x ∈ D) (hD : ring Λ i x ⊆ D) (h : region x.val (2*2^i) ⊆ Λ) :
    ((2:ℝ)^i)^3 * axial ν (12*2^i) / 2 ≤ around G (ring Λ i) q x := by
  have hz (z : ↥Λ) (hz : z ∈ ring Λ i x) : axial ν (12*2^i) / 2 ≤ response G q x z := by
    refine le_trans (div_le_div_of_nonneg_right ?_ zero_le_two) (hp.lower x hx z (hD hz))
    have h₁ := Prediction.inner_lower hν (o := x.val) (r := 2*2^i) (x := z.val) (y := x.val)
      (mem_box_norm.mpr ((mem_ring.mp hz).2.trans_eq (by push_cast; ring)))
      (by rw [sub_self]; exact mem_box_norm.mpr (by rw [norm_zero]; positivity))
    rwa [show 6*(2*2^i) = 12*2^i by ring] at h₁
  have hs := Finset.sum_le_sum hz
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  refine le_trans ?_ hs
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (ring_lower h) (div_nonneg (axial_nonneg hν _) zero_le_two)

/-- The mean number of bad sites in the inner part of an intact panel, for every start. -/
theorem bad_mean (hν : IsFreeBoundaryState betaChi ν) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {o : Site} {v i : ℕ} {D : Finset ↥Λ}, 0 ≤ q → q ≤ 1 →
      frame o v ⊆ Λ → Pristine ν q (observedSites Λ (frame o v)) → 3 ≤ v →
      IsRecord (dyadicLog (boxSum ν)) (5/6) v → 12*2^i ≤ 2^v → D ⊆ observedSites Λ (frame o v) →
      (∀ x ∈ D, region x.val (2*2^i) ⊆ frame o v) → ∀ a : ↥Λ,
        ∑ b ∈ observedSites Λ (frame o v), ∫ t, ((D.filter fun x =>
          x ∈ bad (freeGraph betaChi_pos.le Λ) (ring Λ i) q (t 0)).card:ℝ)
            ∂Marked.law (freeGraph betaChi_pos.le Λ) q a b ≤
          C * ((2:ℝ)^i/2^v)^c * ((2:ℝ)^v)^3 *
            ∑ x ∈ observedSites Λ (frame o v), response (freeGraph betaChi_pos.le Λ) q a x := by
  obtain ⟨c,hc,hp⟩ := axial_power hν
  obtain ⟨d,hd,hl⟩ := axial_lower hν
  have hs := slidingConstant_pos
  refine ⟨c,2048*(slidingConstant*32^2)/d*(2*12^c),hc,by positivity,?_⟩
  intro Λ q o v i D hq hu hf hpr hv hrec hi hD hin a
  let S := observedSites Λ (frame o v)
  have hS {z : ↥Λ} : z ∈ S ↔ z.val ∈ frame o v := mem_observedSites ..
  have hr : 0 < axial ν (12*2^i) := axial_pos hν _
  have hring (x : ↥Λ) (hx : x ∈ D) : ring Λ i x ⊆ S := fun z hz => hS.mpr (hin x hx
    (mem_region.mpr (mem_box_norm.mpr ((mem_ring.mp hz).2.trans_eq (by push_cast; ring)))))
  have hsum := bad_sum (freeGraph betaChi_pos.le Λ) (q := q) (D := D) (D' := S) (Q := ring Λ i)
    (R := ((2:ℝ)^i)^3 * axial ν (12*2^i) / 2) (K := 512*((2:ℝ)^i)^3)
    (T := slidingConstant * 32^2 * boxSum ν (2^v)) (τ := fun b => if b ∈ S then 1 else 0) hq (by positivity)
    (fun x hx => ring_mass hν hpr (hD hx) (hring x hx) ((hin x hx).trans hf)) hD hring
    (fun _ _ => ring_comm.mp) (fun x _ => ring_upper Λ i x) (fun b => by dsimp only; split_ifs <;> norm_num)
    (fun z hz => by
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
      refine le_trans (le_of_eq ?_) (Relative.Probe.frame_row hν hu (hS.mp hz))
      exact Finset.sum_congr rfl fun b _ => response_comm _ _ _ _) a
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => response_nonneg ..))
  have h₁ := hl v hv hrec
  have h₂ := hp (12*2^i) (2^v) (by positivity) hi
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have h₃ : boxSum ν (2^v) ≤ ((2:ℝ)^v)^3/d * (2 * (12^c * ((2:ℝ)^i/2^v)^c) * axial ν (12*2^i)) := by
    have he : (((12*2^i:ℕ):ℝ)/((2^v:ℕ):ℝ))^c = 12^c * ((2:ℝ)^i/2^v)^c := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      push_cast
      ring
    rw [he] at h₂
    have h₄ := h₁.trans h₂
    rw [mul_comm 3 v,pow_mul,mul_div_assoc',div_le_iff₀ hV] at h₄
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [h₄]
  have h₅ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2048*(slidingConstant*32^2)/axial ν (12*2^i))
  refine le_of_eq_of_le ?_ (h₅.trans_eq ?_)
  · field_simp
    ring
  · field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end