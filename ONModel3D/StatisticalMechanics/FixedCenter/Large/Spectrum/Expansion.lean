module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Coefficient
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Pattern

/-! The alternating table as a finite sum of plane waves. Its second part is
the mirror image of the first, center/frequency.md, lines 33–62. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Fold (square period)
open scoped ComplexConjugate

variable {L L' K : ℕ} [NeZero L] [NeZero L'] [NeZero K]

abbrev Index (L L' K : ℕ) : Type := ZMod (2*L') × ZMod (2*L) × ZMod (2*K)

/-- The frequency of a wave in the first part of the table. -/
def direct (a : Index L L' K) : Fin 3 → ℝ :=
  ![angle a.2.2 - angle a.2.1 / 2,angle a.2.2 + angle a.2.1 / 2,angle a.1]

def weight (a : Index L L' K) : ℂ :=
  waveCoefficient L' a.1 * (waveCoefficient L a.2.1 * layerCoefficient K (angle a.2.1) a.2.2)

omit [NeZero K] in
theorem even_layer {n : ℤ} (hK : 0 < K) :
    (Even (n / (K : ℤ)) ↔ n % (2*K : ℕ) < K) ∧
      (Even (n / (K : ℤ)) → n % (2*K : ℕ) = n - n / K / 2 * (2 * K)) := by
  have hp : (0 : ℤ) < K := by exact_mod_cast hK
  have h1 := Int.emod_add_mul_ediv n K
  have h2 := Int.emod_nonneg n hp.ne'
  have h3 := Int.emod_lt_of_pos n hp
  have key (c : ℤ) (r : ℤ) (h0 : 0 ≤ r) (h : r < 2 * K) (hn : n = r + 2 * K * c) :
      n % (2*K : ℕ) = r := by
    rw [hn]
    push_cast
    rw [Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt h0 h
  rcases Int.even_or_odd (n / (K : ℤ)) with he | ho
  · have he' := he
    obtain ⟨c,hc⟩ := he
    have hm := key c (n % K) h2 (by omega) (by rw [hc] at h1; linear_combination -h1)
    refine ⟨iff_of_true he' (by rw [hm]; exact h3),fun _ => ?_⟩
    rw [hm]
    have hc2 : n / (K : ℤ) / 2 = c := by omega
    rw [hc2]
    rw [hc] at h1
    linear_combination h1
  · have hn := Int.not_even_iff_odd.mpr ho
    obtain ⟨c,hc⟩ := ho
    have hm := key c (n % K + K) (by omega) (by omega)
      (by rw [hc] at h1; linear_combination -h1)
    refine ⟨iff_of_false hn (by rw [hm]; omega),fun h => (hn h).elim⟩

theorem layerCycle_cast (α : ℝ) (n : ℤ) : layerCycle K α (n : ZMod (2*K)) =
    if Even (n / (K : ℤ)) then phase ((n - n / K / 2 * (2 * K) : ℤ) * (α/2)) else 0 := by
  have hK := NeZero.pos K
  have h : (((n : ZMod (2*K)).val : ℕ) : ℤ) = n % (2*K : ℕ) := ZMod.val_intCast n
  obtain ⟨h1,h2⟩ := even_layer (n := n) hK
  by_cases he : Even (n / (K : ℤ))
  · have h3 := h1.mp he
    rw [ite_eq_left he,layerCycle,ite_eq_left (by omega),← h2 he,← h]
    push_cast
    rfl
  · have h3 : ¬n % (2*K : ℕ) < K := fun h' => he (h1.mpr h')
    rw [ite_eq_right he,layerCycle,ite_eq_right (by omega)]

omit [NeZero L] [NeZero L'] [NeZero K] in
theorem direct_plane (a : Index L L' K) (x : Site) : plane (direct a) x =
    phase (x 2 * angle a.1) * (phase (x 1 * angle a.2.1) *
      phase (-((x 0 + x 1 : ℤ) * (angle a.2.1 / 2))) * phase ((x 0 + x 1 : ℤ) * angle a.2.2)) := by
  rw [plane,← phase_add,← phase_add,← phase_add,Fin.sum_univ_three]
  congr 1
  simp only [direct,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

theorem part_zero_eq (x : Site) :
    (part L L' K 0 x : ℂ) = ∑ a : Index L L' K, weight a * plane (direct a) x := by
  have h2 : (square L' (x 2) : ℂ) = ∑ l, waveCoefficient L' l * phase (x 2 * angle l) := by
    rw [← squareCycle_cast,fourier_inversion (squareCycle L')]
    exact Finset.sum_congr rfl fun l _ => by rw [wind_phase]; rfl
  have h1 : ((if Even (layerIndex K x) then square L (x 1 - layerIndex K x / 2 * K) else 0 : ℝ) :
      ℂ) = ∑ k, ∑ m, waveCoefficient L k * layerCoefficient K (angle k) m *
        (phase (x 1 * angle k) * phase (-((x 0 + x 1 : ℤ) * (angle k / 2))) *
          phase ((x 0 + x 1 : ℤ) * angle m)) := by
    have hs (k : ZMod (2*L)) : ∑ m, waveCoefficient L k * layerCoefficient K (angle k) m *
        (phase (x 1 * angle k) * phase (-((x 0 + x 1 : ℤ) * (angle k / 2))) *
          phase ((x 0 + x 1 : ℤ) * angle m)) =
        waveCoefficient L k * (phase (x 1 * angle k) *
          phase (-((x 0 + x 1 : ℤ) * (angle k / 2)))) *
            layerCycle K (angle k) ((x 0 + x 1 : ℤ) : ZMod (2*K)) := by
      rw [fourier_inversion (layerCycle K (angle k)),Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [wind_phase,layerCoefficient]
      ring
    simp only [hs,layerCycle_cast]
    change _ = ∑ k, waveCoefficient L k * (phase (x 1 * angle k) *
      phase (-((x 0 + x 1 : ℤ) * (angle k / 2)))) * if Even (layerIndex K x) then
        phase ((x 0 + x 1 - layerIndex K x / 2 * (2 * K) : ℤ) * (angle k / 2)) else 0
    by_cases he : Even (layerIndex K x)
    · simp only [he,ite_true]
      rw [← squareCycle_cast,fourier_inversion (squareCycle L)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [wind_phase,mul_assoc,← phase_add,← phase_add]
      congr 2
      push_cast
      ring
    · simp only [he,ite_false,mul_zero,Finset.sum_const_zero,Complex.ofReal_zero]
  have hp : (part L L' K 0 x : ℂ) = (square L' (x 2) : ℂ) *
      ((if Even (layerIndex K x) then square L (x 1 - layerIndex K x / 2 * K) else 0 : ℝ) : ℂ) := by
    rw [part_zero,← Complex.ofReal_mul]
    congr 1
    split_ifs
    · exact mul_comm _ _
    · exact (mul_zero _).symm
  rw [hp,h1,h2,Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [direct_plane,weight]
  ring

/-- The mirror image of a site for the second part of the table. -/
def mirror (K : ℕ) (x : Site) : Site := ![K - 1 - x 1,K - x 0,x 2]

omit [NeZero L] [NeZero L'] in
theorem part_one_eq_mirror (x : Site) : part L L' K 1 x = part L L' K 0 (mirror K x) := by
  have hK := NeZero.pos K
  have hp : (0 : ℤ) < K := by exact_mod_cast hK
  have hl : layerIndex K (mirror K x) = 1 - layerIndex K x := by
    have h1 := Int.emod_add_mul_ediv (x 0 + x 1) K
    have h2 := Int.emod_nonneg (x 0 + x 1) hp.ne'
    have h3 := Int.emod_lt_of_pos (x 0 + x 1) hp
    unfold layerIndex mirror
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [Int.ediv_eq_iff_of_pos hp]
    constructor <;> nlinarith
  have hm1 : mirror K x 1 = K - x 0 := by simp [mirror]
  have hm2 : mirror K x 2 = x 2 := by simp [mirror]
  rw [part_one,part_zero,hl,hm1,hm2]
  rcases Int.even_or_odd (layerIndex K x) with he | ho
  · have hn : ¬Even (1 - layerIndex K x) := by
      rw [Int.not_even_iff_odd]
      exact odd_one.sub_even he
    rw [ite_eq_left he,ite_eq_right hn]
  · have hn := Int.not_even_iff_odd.mpr ho
    rw [ite_eq_right hn,ite_eq_left (odd_one.sub_odd ho)]
    obtain ⟨c,hc⟩ := ho
    have h1 : layerIndex K x / 2 = c := by omega
    have h2 : (1 - layerIndex K x) / 2 = -c := by omega
    rw [h1,h2]
    congr 2
    ring

/-- The frequency of a wave in the second part of the table. -/
def reverse (a : Index L L' K) : Fin 3 → ℝ := ![-direct a 1,-direct a 0,direct a 2]

omit [NeZero L] [NeZero L'] [NeZero K] in
theorem plane_mirror (a : Index L L' K) (x : Site) :
    plane (direct a) (mirror K x) = plane (direct a) (mirror K 0) * plane (reverse a) x := by
  rw [plane,plane,plane,← phase_add]
  congr 1
  simp only [Fin.sum_univ_three,mirror,reverse,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Pi.zero_apply]
  push_cast
  ring

/-- The frequency and the coefficient for either part. -/
def freqOf (r : Bool) (a : Index L L' K) : Fin 3 → ℝ := bif r then reverse a else direct a

def coefOf (r : Bool) (a : Index L L' K) : ℂ :=
  bif r then weight a * plane (direct a) (mirror K 0) else weight a

def side1 (r : Bool) : Fin 3 := bif r then 1 else 0

theorem norm_coefOf (r : Bool) (a : Index L L' K) : ‖coefOf r a‖ = ‖weight a‖ := by
  cases r
  · rfl
  · change ‖weight a * plane (direct a) (mirror K 0)‖ = _
    rw [norm_mul,norm_plane,mul_one]

theorem part_eq (r : Bool) (x : Site) :
    (part L L' K (side1 r) x : ℂ) = ∑ a : Index L L' K, coefOf r a * plane (freqOf r a) x := by
  cases r
  · exact part_zero_eq x
  · change (part L L' K 1 x : ℂ) = _
    rw [part_one_eq_mirror,part_zero_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [plane_mirror]
    exact (mul_assoc _ _ _).symm

theorem phase_two_pi (z : ℤ) : phase (2 * Real.pi * z) = 1 := by
  rw [phase]
  have h : ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I = z * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h,Complex.exp_int_mul_two_pi_mul_I]

theorem freqOf_period {P : ℕ} (hP : period L L' K ∣ P) (r : Bool) (a : Index L L' K) (z : Site) :
    plane (freqOf r a) ((P : ℤ) • z) = 1 := by
  obtain ⟨c,rfl⟩ := hP
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hL' : (L' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L')
  have h1 : angle a.2.2 * (period L L' K * c : ℕ) =
      2 * Real.pi * ((a.2.2.valMinAbs * (2 * L * L' * c) : ℤ) : ℝ) := by
    rw [angle,period]
    push_cast
    field_simp
    ring
  have h2 : angle a.2.1 / 2 * (period L L' K * c : ℕ) =
      2 * Real.pi * ((a.2.1.valMinAbs * (K * L' * c) : ℤ) : ℝ) := by
    rw [angle,period]
    push_cast
    field_simp
    ring
  have h3 : angle a.1 * (period L L' K * c : ℕ) =
      2 * Real.pi * ((a.1.valMinAbs * (2 * K * L * c) : ℤ) : ℝ) := by
    rw [angle,period]
    push_cast
    field_simp
    ring
  let A := a.2.2.valMinAbs * (2 * L * L' * c)
  let B := a.2.1.valMinAbs * (K * L' * c)
  let C := a.1.valMinAbs * (2 * K * L * c)
  cases r
  · have he : ∑ k, freqOf false a k * (((((period L L' K * c : ℕ) : ℤ) • z) k : ℤ) : ℝ) =
        2 * Real.pi * (((A - B) * z 0 + (A + B) * z 1 + C * z 2 : ℤ) : ℝ) := by
      simp only [Fin.sum_univ_three,freqOf,Bool.cond_false,direct,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val,Pi.smul_apply,smul_eq_mul,A,B,C]
      push_cast at h1 h2 h3 ⊢
      linear_combination (z 0 + z 1 : ℝ) * h1 + (z 1 - z 0 : ℝ) * h2 + (z 2 : ℝ) * h3
    rw [plane,he,phase_two_pi]
  · have he : ∑ k, freqOf true a k * (((((period L L' K * c : ℕ) : ℤ) • z) k : ℤ) : ℝ) =
        2 * Real.pi * ((-(A + B) * z 0 - (A - B) * z 1 + C * z 2 : ℤ) : ℝ) := by
      simp only [Fin.sum_univ_three,freqOf,Bool.cond_true,reverse,direct,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val,Pi.smul_apply,smul_eq_mul,A,B,C]
      push_cast at h1 h2 h3 ⊢
      linear_combination (-z 0 - z 1 : ℝ) * h1 + (z 1 - z 0 : ℝ) * h2 + (z 2 : ℝ) * h3
    rw [plane,he,phase_two_pi]

theorem phase_angle_injective {P : ℕ} [NeZero P] {k l : ZMod P}
    (h : phase (angle k) = phase (angle l)) : k = l := by
  have h1 (k : ZMod P) : phase (angle k) = ZMod.stdAddChar k := by
    have h2 := wind_phase k 1
    rw [Int.cast_one,Int.cast_one,one_mul,wind,mul_one] at h2
    exact h2.symm
  rw [h1,h1] at h
  exact ZMod.injective_stdAddChar h

theorem freqOf_distinct (r : Bool) {a b : Index L L' K} (h : a ≠ b) :
    ∃ v, plane (freqOf r a) v ≠ plane (freqOf r b) v := by
  by_contra hn
  push Not at hn
  have h2 (a : Index L L' K) : plane (freqOf r a) (Pi.single 2 1) = phase (angle a.1) := by
    rw [plane]
    congr 1
    cases r <;> simp [Fin.sum_univ_three,freqOf,direct,reverse]
  have h1 (a : Index L L' K) : plane (freqOf r a) (Pi.single 1 1 - Pi.single 0 1) =
      phase (angle a.2.1) := by
    rw [plane]
    congr 1
    cases r <;> simp [Fin.sum_univ_three,freqOf,direct,reverse] <;> ring
  have e2 := hn (Pi.single 2 1)
  have e1 := hn (Pi.single 1 1 - Pi.single 0 1)
  have e0 := hn (Pi.single 0 1)
  rw [h2,h2] at e2
  rw [h1,h1] at e1
  have f2 := phase_angle_injective e2
  have f1 := phase_angle_injective e1
  have f0 : a.2.2 = b.2.2 := by
    apply phase_angle_injective
    cases r
    · have h0 (a : Index L L' K) : plane (freqOf false a) (Pi.single 0 1) =
          phase (angle a.2.2) * phase (-(angle a.2.1 / 2)) := by
        rw [plane,← phase_add]
        congr 1
        simp [Fin.sum_univ_three,freqOf,direct]
        ring
      rw [h0,h0,f1] at e0
      exact mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [norm_phase]; exact one_ne_zero)) e0
    · have h0 (a : Index L L' K) : plane (freqOf true a) (Pi.single 0 1) =
          conj (phase (angle a.2.2)) * phase (-(angle a.2.1 / 2)) := by
        rw [plane,conj_phase,← phase_add]
        congr 1
        simp [Fin.sum_univ_three,freqOf,direct,reverse]
        ring
      rw [h0,h0,f1] at e0
      exact (starRingEnd ℂ).injective
        (mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [norm_phase]; exact one_ne_zero)) e0)
  exact h (Prod.ext f2 (Prod.ext f1 f0))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
