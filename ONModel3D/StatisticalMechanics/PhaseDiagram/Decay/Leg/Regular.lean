module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Average

/-! Ordinary growth at a record of the second charge, twoplane/regular.md (1). An
ordinary label at a shorter distance is compared with the averaged three-point function
at the record, and the far end is averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Growth hiding Exchange
open Tensor (shell)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- A shell is covered by boundedly many annuli. -/
theorem shell_cover {a : ℝ} {L R δ t : ℕ} (hδ : 0 < δ) (ht : t ≤ δ) (ha : (4 * δ : ℝ) ≤ a * R)
    {J : ℕ} (hJ : L * R ≤ J * δ) :
    shell a L R ⊆ (Finset.Icc 3 J).biUnion fun k => annulus (k * δ) t := by
  intro u hu
  obtain ⟨h₁,h₂⟩ := mem_shell.mp hu
  have h₃ : 4 * δ ≤ radius u := by exact_mod_cast ha.trans h₂
  have h₄ := Nat.div_add_mod (radius u) δ
  have h₅ := Nat.mod_lt (radius u) hδ
  have h₆ : 4 ≤ radius u / δ := (Nat.le_div_iff_mul_le hδ).mpr h₃
  have h₇ : radius u / δ ≤ J := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; omega)
  refine Finset.mem_biUnion.mpr ⟨radius u / δ,Finset.mem_Icc.mpr ⟨by omega,h₇⟩,mem_annulus.mpr ?_⟩
  have h₈ : 4 * δ ≤ radius u / δ * δ := Nat.mul_le_mul_right δ h₆
  rw [Nat.mul_comm δ] at h₄
  omega

theorem sum_cover {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset Site) {f : Site → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ k ∈ s, ∑ x ∈ t k, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hk]
    have h := Finset.sum_union_inter (s₁ := t k) (s₂ := s.biUnion t) (f := f)
    have := Finset.sum_nonneg fun x (_ : x ∈ t k ∩ s.biUnion t) => hf x
    linarith

/-- The far end summed over a shell at a record. -/
theorem far_shell (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (C₀ : ℝ)
    {a : ℝ} (ha : 0 < a) (L : ℕ) : ∃ (C : ℝ) (k R₀ : ℕ), 0 < C ∧ 1 ≤ k ∧ 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      IsRecord (double i j ν) ρ C₀ R → ∀ y : Site, 1 ≤ radius y → k * radius y ≤ R →
        ∑ v ∈ shell a L R, triple i j ν 0 y v ≤
          C * ((R:ℝ) ^ 3 * axial i j ν R * envelope i j ν ρ (radius y)) := by
  have p := profile h hij
  obtain ⟨Z,hZ,hf⟩ := far_average h hij hρ hρ'
  obtain ⟨q,hq⟩ := exists_nat_ge (4 / a)
  have hq₀ : 0 < q := by
    have : (0:ℝ) < q := (by positivity : 0 < 4 / a).trans_le hq
    exact_mod_cast this
  let J := 2 * q * (L + 1)
  obtain ⟨K,R₁,hK,hR₁,hc⟩ := record_comparable h hij hρ C₀ (16 * q + J)
  have hZ₀ : 0 < Z := one_pos.trans_le hZ
  refine ⟨(J + 1) * (Z * ((J:ℝ) ^ 3 * K)),32 * (2 * q),max R₁ (4 * q),by positivity,by omega,
    by omega,fun R hR hrec y hy hyR => ?_⟩
  have hR₁' : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR₂ : 4 * q ≤ R := (le_max_right _ _).trans hR
  let δ := R / q
  have hδ₄ : 4 ≤ δ := (Nat.le_div_iff_mul_le hq₀).mpr (by omega)
  have hδR : q * δ ≤ R := Nat.mul_div_le R q
  have hRδ : R ≤ 2 * q * δ := by
    have := Nat.div_add_mod R q
    have := Nat.mod_lt R hq₀
    have : q * 1 ≤ q * δ := Nat.mul_le_mul_left q (by omega)
    calc R ≤ q * δ + q := by change q * δ + R % q = R at *; omega
      _ ≤ 2 * q * δ := by rw [Nat.mul_assoc]; omega
  have hyδ : 32 * radius y ≤ δ := by
    refine (Nat.le_div_iff_mul_le hq₀).mpr (le_trans ?_ hyR)
    nlinarith [Nat.zero_le (radius y * q)]
  have hE := p.envelope_pos (ρ := ρ) hy
  have hg := p.pos R
  have hR₀ : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hcov := shell_cover (a := a) (L := L) (R := R) (δ := δ) (t := radius y) (J := J)
    (by omega) (by omega) (by
      have h₁ : (q * δ : ℝ) ≤ R := by exact_mod_cast hδR
      have h₂ : 4 ≤ q * a := (div_le_iff₀ ha).mp hq
      have h₃ : (0:ℝ) ≤ δ := Nat.cast_nonneg _
      nlinarith) (by
      calc L * R ≤ (L + 1) * (2 * q * δ) := Nat.mul_le_mul (by omega) hRδ
        _ = J * δ := by unfold J; ring)
  have piece (k : ℕ) (hk : k ∈ Finset.Icc 3 J) :
      ∑ v ∈ annulus (k * δ) (radius y), triple i j ν 0 y v ≤
        Z * ((J:ℝ) ^ 3 * K) * ((R:ℝ) ^ 3 * axial i j ν R * envelope i j ν ρ (radius y)) := by
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
    have hkδ : 3 * δ ≤ k * δ := Nat.mul_le_mul_right δ hk₁
    refine (hf _ hy y rfl (k * δ) (by omega)).trans ?_
    have h₁ : ((k * δ : ℕ) : ℝ) ≤ J * R := by
      have : k * δ ≤ J * R := Nat.mul_le_mul hk₂ ((Nat.div_le_self _ _))
      exact_mod_cast this
    have h₂ : axial i j ν (k * δ / 4) ≤ K * axial i j ν R := by
      refine (p.anti (by omega : δ / 4 ≤ k * δ / 4)).trans (hc R hR₁' hrec (δ / 4) ?_ ?_).1
      · have : δ ≤ 4 * (δ / 4) + 3 := by omega
        have h₃ : 1 ≤ δ / 4 := by omega
        calc R ≤ 2 * q * δ := hRδ
          _ ≤ 2 * q * (8 * (δ / 4)) := Nat.mul_le_mul_left _ (by omega)
          _ = 16 * q * (δ / 4) := by ring
          _ ≤ (16 * q + J) * (δ / 4) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      · exact ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)).trans
          (Nat.le_mul_of_pos_left _ (by omega))
    have h₄ := (p.pos (k * δ / 4)).le
    calc _ ≤ Z * ((J * R : ℝ) ^ 3 * (K * axial i j ν R) * envelope i j ν ρ (radius y)) := by gcongr
      _ = _ := by ring
  calc ∑ v ∈ shell a L R, triple i j ν 0 y v
      ≤ ∑ v ∈ (Finset.Icc 3 J).biUnion fun k => annulus (k * δ) (radius y), triple i j ν 0 y v :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => p.triple_nonneg _ _ _
    _ ≤ ∑ k ∈ Finset.Icc 3 J, ∑ v ∈ annulus (k * δ) (radius y), triple i j ν 0 y v :=
        sum_cover _ _ fun _ => p.triple_nonneg _ _ _
    _ ≤ (Finset.Icc 3 J).card • (Z * ((J:ℝ) ^ 3 * K) *
          ((R:ℝ) ^ 3 * axial i j ν R * envelope i j ν ρ (radius y))) :=
        Finset.sum_le_card_nsmul _ _ _ piece
    _ ≤ _ := by
        rw [nsmul_eq_mul,Nat.card_Icc]
        have : ((J + 1 - 3 : ℕ) : ℝ) ≤ J + 1 := by exact_mod_cast (by omega : J + 1 - 3 ≤ J + 1)
        rw [mul_assoc ((J:ℝ) + 1)]
        exact mul_le_mul_of_nonneg_right this (by positivity)

/-- The ratio of the two amplitudes at a record is at most the one at a shorter distance,
regular.md (1). -/
theorem amplitude_ratio (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (C₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R → IsRecord (double i j ν) ρ C₀ R →
      axial i j ν r * double i j ν R ≤ C * (axial i j ν R * envelope i j ν ρ r) := by
  have p := profile h hij
  have e := Product.exchange hij h
  obtain ⟨a,ha,L,c,hc,R₁,h₁⟩ := triple_average h hij hρ hρ' C₀
  obtain ⟨A,k,R₂,hA,hk,hR₂,h₂⟩ := far_shell h hij hρ hρ' C₀ ha L
  obtain ⟨K,R₃,hK,hR₃,h₃⟩ := record_comparable h hij hρ C₀ (max k (max L ⌈a⁻¹⌉₊))
  let Λ := max k (max L ⌈a⁻¹⌉₊)
  let R₀ := max R₁ (max R₂ R₃)
  let S : ℝ := (2 * L + 1) ^ 3
  let C := max (4 * K * S * A / c) (max K (1 / (axial i j ν R₀ * double i j ν R₀) *
    double i j ν 1))
  refine ⟨C,lt_max_of_lt_right (lt_max_of_lt_left (by linarith)),fun r R hr hrR hrec => ?_⟩
  have hg := p.pos R
  have hb := p.double_pos R
  have hgr := p.pos r
  have hE := p.envelope_pos (ρ := ρ) hr
  have hRr : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  by_cases hR : R₀ ≤ R
  swap
  · -- finitely many radii
    have h₄ : axial i j ν R₀ ≤ axial i j ν R := p.anti (by omega)
    have h₅ : double i j ν R₀ ≤ envelope i j ν ρ r :=
      (p.double_anti (by omega)).trans (double_le_envelope hr)
    have h₆ : axial i j ν r * double i j ν R ≤ 1 * double i j ν 1 :=
      mul_le_mul (p.le_one r) (p.double_anti (by omega)) hb.le one_pos.le
    have h₇ := p.pos R₀
    have h₈ := p.double_pos R₀
    have h₉ := p.double_pos 1
    calc _ ≤ 1 * double i j ν 1 := h₆
      _ = 1 / (axial i j ν R₀ * double i j ν R₀) * double i j ν 1 *
            (axial i j ν R₀ * double i j ν R₀) := by field_simp
      _ ≤ C * (axial i j ν R * envelope i j ν ρ r) := by
          refine mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
            (mul_le_mul h₄ h₅ h₈.le hg.le) (by positivity) ?_
          exact ((by positivity : (0:ℝ) ≤ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR₂' : R₂ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR₃' : R₃ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hcmp := h₃ R hR₃' hrec
  have hkΛ : k ≤ Λ := le_max_left _ _
  have hLΛ : L ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have haΛ : a⁻¹ ≤ Λ := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right L _).trans (le_max_right k _))
  by_cases hkr : k * r ≤ R
  swap
  · have h₄ := (hcmp r (le_trans (by omega) (Nat.mul_le_mul_right r hkΛ))
      (hrR.trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le hk hkΛ)))).1
    have h₅ : double i j ν R ≤ envelope i j ν ρ r :=
      (p.double_anti hrR).trans (double_le_envelope hr)
    calc _ ≤ K * axial i j ν R * envelope i j ν ρ r := mul_le_mul h₄ h₅ hb.le (by positivity)
      _ = K * (axial i j ν R * envelope i j ν ρ r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (by positivity)
  -- the average of the triangle inequality
  let T := shell a L R
  have hord : ∑ v ∈ T, charge i j 1 ν v ≤ S * (R:ℝ) ^ 3 * (K * axial i j ν R) := by
    refine (Finset.sum_le_card_nsmul _ _ (K * axial i j ν R) fun v hv => ?_).trans ?_
    · obtain ⟨hv₁,hv₂⟩ := mem_shell.mp hv
      refine (p.axis_le v).trans (hcmp _ ?_ (hv₁.trans (Nat.mul_le_mul_right R hLΛ))).1
      have h₄ : (R:ℝ) ≤ Λ * radius v := by
        calc (R:ℝ) = a⁻¹ * (a * R) := by field_simp
          _ ≤ Λ * radius v := mul_le_mul haΛ hv₂ (by positivity) (Nat.cast_nonneg _)
      exact_mod_cast h₄
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h₄ : T.card ≤ (2 * (L * R) + 1) ^ 3 := by
        rw [← Pressure.box_card]; exact Finset.card_filter_le _ _
      calc (T.card : ℝ) ≤ ((2 * (L * R) + 1) ^ 3 : ℕ) := by exact_mod_cast h₄
        _ ≤ ((2 * L + 1) * R : ℝ) ^ 3 := by
            push_cast
            refine pow_le_pow_left₀ (by positivity) ?_ 3
            have : (1:ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
            nlinarith
        _ = _ := by ring
  have hfar := h₂ R hR₂' hrec (axis r) (by rw [radius_axis]; exact hr) (by rwa [radius_axis])
  rw [radius_axis] at hfar
  have hlow := h₁ R hR₁ hrec
  let O := ∑ v ∈ T, charge i j 1 ν v
  let F := ∑ v ∈ T, triple i j ν 0 (axis r) v
  have hO : 0 ≤ O := Finset.sum_nonneg fun _ _ => p.charge_nonneg _
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => p.triple_nonneg _ _ _
  have htri : axial i j ν r * ∑ u ∈ T, ∑ v ∈ T, triple i j ν 0 u v ≤ 4 * (O * F) := by
    calc _ = ∑ u ∈ T, ∑ v ∈ T, axial i j ν r * triple i j ν 0 u v := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ u ∈ T, ∑ v ∈ T, (2 * (charge i j 1 ν v * triple i j ν 0 (axis r) u) +
            2 * (charge i j 1 ν u * triple i j ν 0 (axis r) v)) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          have ht := e.triangle p 0 u v (axis r)
          rw [sub_zero,sub_zero,sub_zero,triple_comm 0 u (axis r),triple_comm 0 v (axis r)] at ht
          exact ht
      _ = _ := by
          simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
          unfold O F
          ring
  have hOF := mul_le_mul hord hfar hF (by positivity)
  have hmain : c * (R:ℝ) ^ 6 * axial i j ν R * (axial i j ν r * double i j ν R) ≤
      c * (R:ℝ) ^ 6 * axial i j ν R *
        (4 * K * S * A / c * (axial i j ν R * envelope i j ν ρ r)) := by
    calc _ = axial i j ν r * (c * (R:ℝ) ^ 6 * axial i j ν R * double i j ν R) := by ring
      _ ≤ 4 * (S * (R:ℝ) ^ 3 * (K * axial i j ν R) *
            (A * ((R:ℝ) ^ 3 * axial i j ν R * envelope i j ν ρ r))) :=
          (mul_le_mul_of_nonneg_left hlow hgr.le).trans (htri.trans
            (mul_le_mul_of_nonneg_left hOF (by norm_num)))
      _ = _ := by field_simp
  refine (le_of_mul_le_mul_left hmain (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The ordinary axial values at shorter distances, regular.md (1). -/
theorem ordinary_ratio (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (C₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R → IsRecord (double i j ν) ρ C₀ R →
      axial i j ν r ≤ C * ((R:ℝ) / r) ^ ρ * axial i j ν R := by
  have p := profile h hij
  obtain ⟨C,hC,hc⟩ := amplitude_ratio h hij hρ hρ' C₀
  refine ⟨C * max C₀ 1,by positivity,fun r R hr hrR hrec => ?_⟩
  have hb := p.double_pos R
  have hg := p.pos R
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h₁ := (envelope_scale (i := i) (j := j) (ν := ν) (ρ := ρ) hr hrR).trans
    (mul_le_mul_of_nonneg_left ((record_iff (hr.trans hrR)).mp hrec) (by positivity))
  have h₂ : axial i j ν r * double i j ν R ≤
      C * max C₀ 1 * ((R:ℝ) / r) ^ ρ * axial i j ν R * double i j ν R := by
    calc _ ≤ C * (axial i j ν R * (((R:ℝ) / r) ^ ρ * (C₀ * double i j ν R))) :=
          (hc r R hr hrR hrec).trans (by gcongr)
      _ ≤ C * (axial i j ν R * (((R:ℝ) / r) ^ ρ * (max C₀ 1 * double i j ν R))) := by
          gcongr; exact le_max_left _ _
      _ = _ := by ring
  exact le_of_mul_le_mul_right h₂ hb

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
