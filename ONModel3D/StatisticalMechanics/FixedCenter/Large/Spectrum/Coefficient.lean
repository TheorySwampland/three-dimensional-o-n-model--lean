module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Pattern
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Harmonic
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Frequency

/-! Fourier coefficients of a square wave and of the indicator of every
second layer. Frequencies of the layers far from the frequency of the wave
carry little mass, center/frequency.md, lines 40–62. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Fold (square)
open scoped ComplexConjugate

section Square

variable {L : ℕ} [NeZero L]

instance : NeZero (2 * L) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- The square wave on its cycle. -/
def squareCycle (L : ℕ) [NeZero L] (x : ZMod (2*L)) : ℂ := (square L x.val : ℂ)

theorem squareCycle_cast (x : ℤ) : squareCycle L (x : ZMod (2*L)) = square L x := by
  have h : (((x : ZMod (2*L)).val : ℕ) : ℤ) = x % (2*L : ℕ) := ZMod.val_intCast x
  rw [squareCycle,h]
  have h1 : x = x % (2*L : ℕ) + 2 * L * (x / (2*L : ℕ)) := by
    have h2 := Int.emod_add_mul_ediv x (2*L : ℕ)
    push_cast at h2 ⊢
    linarith only [h2]
  conv_rhs => rw [h1,Fold.square_add]

theorem norm_squareCycle (x : ZMod (2*L)) : ‖squareCycle L x‖ = 1 := by
  rw [squareCycle,Complex.norm_real,Real.norm_eq_abs,Fold.abs_square]

theorem sum_zmod {P : ℕ} [NeZero P] (F : ZMod P → ℂ) :
    ∑ x, F x = ∑ x ∈ Finset.range P, F (x : ZMod P) := by
  refine (Finset.sum_nbij' (fun x : ℕ => (x : ZMod P)) ZMod.val ?_ ?_ ?_ ?_ ?_).symm
  · exact fun _ _ => Finset.mem_univ _
  · exact fun x _ => Finset.mem_range.mpr (ZMod.val_lt x)
  · exact fun x hx => ZMod.val_cast_of_lt (Finset.mem_range.mp hx)
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun _ _ => rfl

def waveCoefficient (L : ℕ) [NeZero L] (k : ZMod (2*L)) : ℂ := coefficient (squareCycle L) k

theorem waveCoefficient_eq (k : ZMod (2*L)) : waveCoefficient L k =
    (1 - phase (-angle k)^L) * ramp L (-angle k) / (2*L : ℕ) := by
  rw [waveCoefficient,coefficient,sum_zmod]
  congr 1
  have hw (x : ℕ) : conj (wind k (x : ZMod (2*L))) = phase (-angle k)^x := by
    have h := wind_phase k (x : ℤ)
    rw [Int.cast_natCast] at h
    rw [h,conj_phase,← phase_nat]
    congr 1
    push_cast
    ring
  have hs1 (x : ℕ) (hx : x < L) : squareCycle L (x : ZMod (2*L)) = 1 := by
    rw [squareCycle,ZMod.val_cast_of_lt (by omega),square]
    have h : ((x : ℕ) : ℤ) / (L : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [h]
    simp
  have hs2 (x : ℕ) (hx : x < L) : squareCycle L ((L + x : ℕ) : ZMod (2*L)) = -1 := by
    rw [squareCycle,ZMod.val_cast_of_lt (by omega),square]
    have h : ((L + x : ℕ) : ℤ) / (L : ℤ) = 1 := by
      rw [Int.ediv_eq_iff_of_pos (by have := NeZero.pos L; omega)]
      constructor <;> push_cast <;> omega
    rw [h]
    simp
  rw [show Finset.range (2*L) = Finset.range (L + L) by rw [two_mul],Finset.sum_range_add,ramp,
    sub_mul,one_mul,Finset.mul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [hs1 x (Finset.mem_range.mp hx),hw,one_mul]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [hs2 x (Finset.mem_range.mp hx),hw,pow_add,neg_one_mul]

/-- The distance of a frequency from zero. -/
def level {P : ℕ} (k : ZMod P) : ℕ := k.valMinAbs.natAbs

theorem level_eq_zero {P : ℕ} {k : ZMod P} : level k = 0 ↔ k = 0 := by
  rw [level,Int.natAbs_eq_zero,ZMod.valMinAbs_eq_zero]

theorem abs_angle (k : ZMod (2*L)) : |angle k| = Real.pi * level k / L := by
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  rw [angle,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi),Nat.abs_cast,level,
    Nat.cast_natAbs,Int.cast_abs]
  push_cast
  field_simp

theorem waveCoefficient_zero : waveCoefficient L 0 = 0 := by
  have h : angle (0 : ZMod (2*L)) = 0 := by simp [angle]
  rw [waveCoefficient_eq,h,neg_zero,phase_zero,one_pow,sub_self,zero_mul,zero_div]

theorem norm_waveCoefficient_sq (k : ZMod (2*L)) :
    ‖waveCoefficient L k‖^2 ≤ ((level k : ℝ)^2)⁻¹ := by
  by_cases hk : k = 0
  · subst hk
    rw [waveCoefficient_zero,norm_zero,sq,zero_mul]
    positivity
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hh : (0:ℝ) < level k := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero fun h => hk (level_eq_zero.mp h))
  have ha : 0 < |angle k| := by
    rw [abs_angle]
    have := Real.pi_pos
    positivity
  have h1 : ‖1 - phase (-angle k)^L‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_pow,norm_phase,one_pow]
    norm_num
  have h2 := norm_ramp_le_inv L (neg_ne_zero.mpr (abs_pos.mp ha))
    ((abs_neg _).trans_le (abs_angle_le k))
  rw [abs_neg] at h2
  have h3 : ‖waveCoefficient L k‖ ≤ (level k : ℝ)⁻¹ := by
    rw [waveCoefficient_eq,norm_div,norm_mul,Complex.norm_natCast]
    have h4 := mul_le_mul h1 h2 (norm_nonneg _) two_pos.le
    refine (div_le_div_of_nonneg_right h4 (Nat.cast_nonneg _)).trans_eq ?_
    rw [abs_angle]
    have := Real.pi_pos
    push_cast
    field_simp
  exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (inv_pow _ _)

theorem sum_waveCoefficient : ∑ k, ‖waveCoefficient L k‖^2 = 1 := by
  have h := sum_coefficient (squareCycle L)
  simp only [norm_squareCycle,one_pow,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    mul_one] at h
  exact h.trans (div_self (Nat.cast_ne_zero.mpr (NeZero.ne (2*L))))

end Square

section Layer

variable {K : ℕ} [NeZero K]

/-- Every second layer, carrying half of the wave phase. -/
def layerCycle (K : ℕ) [NeZero K] (α : ℝ) (x : ZMod (2*K)) : ℂ :=
  if x.val < K then phase (x.val * (α/2)) else 0

theorem norm_layerCycle_le (α : ℝ) (x : ZMod (2*K)) : ‖layerCycle K α x‖ ≤ 1 := by
  unfold layerCycle
  split_ifs
  · exact (norm_phase _).le
  · rw [norm_zero]
    exact zero_le_one

def layerCoefficient (K : ℕ) [NeZero K] (α : ℝ) (m : ZMod (2*K)) : ℂ :=
  coefficient (layerCycle K α) m

theorem norm_layerCoefficient_le (α : ℝ) (m : ZMod (2*K)) : ‖layerCoefficient K α m‖ ≤ 1 := by
  have hK : (0:ℝ) < (2*K : ℕ) := Nat.cast_pos.mpr (NeZero.pos (2*K))
  rw [layerCoefficient,coefficient,norm_div,Complex.norm_natCast,div_le_one hK]
  refine (norm_sum_le _ _).trans ?_
  have h (x : ZMod (2*K)) : ‖layerCycle K α x * conj (wind m x)‖ ≤ 1 := by
    have h1 : ‖wind m x‖ = 1 := by
      have h2 := wind_phase m (x.val : ℤ)
      rw [Int.cast_natCast,ZMod.natCast_zmod_val] at h2
      rw [h2,norm_phase]
    rw [norm_mul,Complex.norm_conj,h1,mul_one]
    exact norm_layerCycle_le α x
  refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => h x).trans_eq ?_
  rw [Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]

/-- The modulus of continuity of a layer read in frequency space. -/
theorem layer_modulus (α : ℝ) {g : ℕ} (hg : g ≤ K) :
    ∑ m, ‖layerCoefficient K α m‖^2 * (2 - 2 * Real.cos (g * (angle m - α/2))) ≤ (g:ℝ) / K := by
  let f := layerCycle K α
  let F (x : ZMod (2*K)) : ℂ := f x - phase (-(g * (α/2))) * f (x + (g : ZMod (2*K)))
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hc (m : ZMod (2*K)) : coefficient F m =
      layerCoefficient K α m * (1 - phase (g * (angle m - α/2))) := by
    have h1 : ∑ y, f (y + (g : ZMod (2*K))) * conj (wind m y) =
        (∑ y, f y * conj (wind m y)) * wind m (g : ZMod (2*K)) := by
      rw [← Equiv.sum_comp (Equiv.subRight (g : ZMod (2*K)))
        (fun y => f (y + (g : ZMod (2*K))) * conj (wind m y)),Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Equiv.subRight_apply,sub_add_cancel,← wind_neg,neg_sub,sub_eq_add_neg,wind_add,wind_neg]
      ring
    have h2 : wind m (g : ZMod (2*K)) = phase (g * angle m) := by
      have h := wind_phase m (g : ℤ)
      rwa [Int.cast_natCast,Int.cast_natCast] at h
    have h3 : phase (g * (angle m - α/2)) = phase (-(g * (α/2))) * phase (g * angle m) := by
      rw [← phase_add]
      congr 1
      ring
    rw [coefficient,layerCoefficient,coefficient]
    simp only [F,sub_mul,Finset.sum_sub_distrib,mul_assoc]
    rw [← Finset.mul_sum,h1,h2,h3]
    ring
  have hn (m : ZMod (2*K)) : ‖coefficient F m‖^2 =
      ‖layerCoefficient K α m‖^2 * (2 - 2 * Real.cos (g * (angle m - α/2))) := by
    have h1 (φ : ℝ) : ‖1 - phase φ‖^2 = 2 - 2 * Real.cos φ := by
      have h2 : (phase φ).re = Real.cos φ := Complex.exp_ofReal_mul_I_re φ
      have h3 : (phase φ).im = Real.sin φ := Complex.exp_ofReal_mul_I_im φ
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,h2,h3,
        Complex.one_re,Complex.one_im]
      linear_combination Real.sin_sq_add_cos_sq φ
    rw [hc,norm_mul,mul_pow,h1]
  have hF (x : ZMod (2*K)) : ‖F x‖^2 ≤ (if K - g ≤ x.val ∧ x.val < K then 1 else 0) +
      if 2*K - g ≤ x.val then 1 else 0 := by
    have hx := ZMod.val_lt x
    have hv : (x + (g : ZMod (2*K))).val =
        if x.val + g < 2*K then x.val + g else x.val + g - 2*K := by
      have hgv : ((g : ℕ) : ZMod (2*K)).val = g := ZMod.val_cast_of_lt (by
        have := NeZero.pos K
        omega)
      split_ifs with h
      · rw [ZMod.val_add_of_lt (by rwa [hgv]),hgv]
      · have h' := ZMod.val_add_val_of_le (a := x) (b := (g : ZMod (2*K))) (by
          rw [hgv]
          omega)
        rw [hgv] at h'
        omega
    have hone : ‖phase (-(g * (α/2)))‖ = 1 := norm_phase _
    by_cases h1 : x.val < K
    · by_cases h2 : x.val + g < K
      · have h3 : F x = 0 := by
          simp only [F,f,layerCycle]
          rw [hv]
          simp only [ite_eq_left (show x.val + g < 2*K by omega),ite_eq_left h1,ite_eq_left h2]
          rw [← phase_add,sub_eq_zero]
          congr 1
          push_cast
          ring
        rw [h3,norm_zero,sq,zero_mul]
        split_ifs <;> norm_num
      · have h3 : ‖F x‖ ≤ 1 := by
          simp only [F,f,layerCycle]
          rw [hv]
          simp only [ite_eq_left (show x.val + g < 2*K by omega),ite_eq_left h1,ite_eq_right h2,
            mul_zero,sub_zero]
          exact (norm_phase _).le
        rw [ite_eq_left ⟨by omega,h1⟩]
        have h4 := pow_le_one₀ (norm_nonneg (F x)) h3 (n := 2)
        split_ifs <;> linarith
    · by_cases h2 : x.val + g < 2*K
      · have h3 : F x = 0 := by
          simp only [F,f,layerCycle]
          rw [hv]
          simp only [ite_eq_left h2,ite_eq_right h1,ite_eq_right (show ¬x.val + g < K by omega),
            mul_zero,sub_zero]
        rw [h3,norm_zero,sq,zero_mul]
        split_ifs <;> norm_num
      · have h3 : ‖F x‖ ≤ 1 := by
          simp only [F,f]
          rw [show layerCycle K α x = 0 from ite_eq_right h1,zero_sub,norm_neg,norm_mul,hone,
            one_mul]
          exact norm_layerCycle_le α _
        rw [ite_eq_left (show 2*K - g ≤ x.val by omega)]
        have h4 := pow_le_one₀ (norm_nonneg (F x)) h3 (n := 2)
        split_ifs <;> linarith
  have hs := sum_coefficient F
  simp only [hn] at hs
  rw [hs]
  have hcount : ∑ x : ZMod (2*K), ((if K - g ≤ x.val ∧ x.val < K then (1:ℝ) else 0) +
      if 2*K - g ≤ x.val then 1 else 0) = 2 * g := by
    rw [sum_cast]
    have hv (x : ℕ) (hx : x ∈ Finset.range (2*K)) : ((x : ℕ) : ZMod (2*K)).val = x :=
      ZMod.val_cast_of_lt (Finset.mem_range.mp hx)
    rw [Finset.sum_congr rfl fun x hx => by rw [hv x hx],Finset.sum_add_distrib,Finset.sum_boole,
      Finset.sum_boole]
    have h1 : (Finset.range (2*K)).filter (fun x => K - g ≤ x ∧ x < K) = Finset.Ico (K-g) K := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
      omega
    have h2 : (Finset.range (2*K)).filter (fun x => 2*K - g ≤ x) =
        Finset.Ico (2*K-g) (2*K) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
      omega
    rw [h1,h2,Nat.card_Ico,Nat.card_Ico,show K - (K-g) = g by omega,
      show 2*K - (2*K-g) = g by omega]
    ring
  have hle := (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hF x).trans_eq hcount
  refine (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)).trans_eq ?_
  push_cast
  field_simp

/-- The frequencies of a layer close to half of the wave frequency. -/
def Near (α : ℝ) (m : ZMod (2*K)) : Prop := |angle m - α/2| ≤ |α|/4

theorem far_mass {α : ℝ} (h0 : 0 < |α|) (h1 : |α| ≤ Real.pi) {G : ℕ}
    (hG : 4 * Real.pi / |α| ≤ G) (hGK : G ≤ K) (S : Finset (ZMod (2*K)))
    (hS : ∀ m ∈ S, ¬Near α m) : ∑ m ∈ S, ‖layerCoefficient K α m‖^2 ≤ (G:ℝ) / K := by
  have hp := Real.pi_pos
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hG4 : (4:ℝ) ≤ G := by
    refine le_trans ?_ hG
    rw [le_div_iff₀ h0]
    linarith only [h1]
  have hG0 : 0 < G := Nat.cast_pos.mp ((by norm_num : (0:ℝ) < 4).trans_le hG4)
  have hG0' : (0:ℝ) < G := Nat.cast_pos.mpr hG0
  have hlow (m : ZMod (2*K)) (hm : m ∈ S) :
      (G:ℝ) ≤ ∑ g ∈ Finset.range G, (2 - 2 * Real.cos (((g+1 : ℕ) : ℝ) * (angle m - α/2))) := by
    let φ := angle m - α/2
    have hφ : |α|/4 < |φ| := not_le.mp (hS m hm)
    have hφ2 : |φ| ≤ 3/2 * Real.pi := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div,abs_two]
      linarith only [abs_angle_le m,h1]
    have hmin : Real.pi / G ≤ |α|/4 := by
      rw [div_le_iff₀ h0] at hG
      rw [div_le_iff₀ hG0']
      linarith only [hG]
    obtain ⟨θ,h2,h3,h4⟩ : ∃ θ : ℝ, Real.pi / G ≤ θ ∧ θ ≤ Real.pi ∧
        ∀ g : ℕ, Real.cos (g * φ) = Real.cos (g * θ) := by
      rcases le_total |φ| Real.pi with h | h
      · refine ⟨|φ|,hmin.trans hφ.le,h,fun g => ?_⟩
        rw [← Real.cos_abs ((g:ℝ) * φ),abs_mul,Nat.abs_cast]
      · refine ⟨2 * Real.pi - |φ|,?_,by linarith only [h],fun g => ?_⟩
        · linarith only [hmin,h1,hφ2,hp]
        · rw [← Real.cos_abs ((g:ℝ) * φ),abs_mul,Nat.abs_cast,
            show (g:ℝ) * (2 * Real.pi - |φ|) = g * (2 * Real.pi) - g * |φ| by ring,
            Real.cos_nat_mul_two_pi_sub]
    have h5 := sum_cos_le hG0 h2 h3
    have h6 (g : ℕ) : Real.cos (((g+1 : ℕ) : ℝ) * φ) = Real.cos (θ * (g+1)) := by
      rw [h4,mul_comm]
      push_cast
      rfl
    change _ ≤ ∑ g ∈ Finset.range G, (2 - 2 * Real.cos (((g+1 : ℕ) : ℝ) * φ))
    simp only [h6]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    linarith only [h5]
  have hsum : ∑ g ∈ Finset.range G, ∑ m, ‖layerCoefficient K α m‖^2 *
      (2 - 2 * Real.cos (((g+1 : ℕ) : ℝ) * (angle m - α/2))) ≤ (G:ℝ) * (G / K) := by
    refine (Finset.sum_le_card_nsmul _ _ ((G:ℝ)/K) fun g hg => ?_).trans_eq (by
      rw [Finset.card_range,nsmul_eq_mul])
    have hg' := Finset.mem_range.mp hg
    refine (layer_modulus α (by omega : g+1 ≤ K)).trans ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hg') hK.le
  rw [Finset.sum_comm] at hsum
  have hnn (m : ZMod (2*K)) : 0 ≤ ∑ g ∈ Finset.range G, ‖layerCoefficient K α m‖^2 *
      (2 - 2 * Real.cos (((g+1 : ℕ) : ℝ) * (angle m - α/2))) :=
    Finset.sum_nonneg fun g _ => mul_nonneg (sq_nonneg _) (by
      linarith only [Real.cos_le_one (((g+1 : ℕ) : ℝ) * (angle m - α/2))])
  have hle : ∑ m ∈ S, ‖layerCoefficient K α m‖^2 * (G:ℝ) ≤ (G:ℝ) * (G / K) := by
    refine le_trans ?_ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun m _ _ => hnn m).trans hsum)
    refine Finset.sum_le_sum fun m hm => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hlow m hm) (sq_nonneg _)
  rw [← Finset.sum_mul,mul_comm] at hle
  exact le_of_mul_le_mul_left hle hG0'

end Layer

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
