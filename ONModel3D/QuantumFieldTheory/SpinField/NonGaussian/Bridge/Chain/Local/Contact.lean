module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Grain

/-! Partition a mark into cells of a small macroscopic size. The sum over all cells of a high moment of the time in one cell is as small as desired, uniformly in the lattice scale and in the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold Relative
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Prediction (observedSites mem_observedSites)
open Relative.Probe (frame lifted_points frame_mem)
open Harmonic.Spatial (point point_apply)
open Marks (dose powerTime ensemble)
open Critical (mem_box_norm)
open Long.Profile (Selected Scope)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η M M' : ℝ} {L : ℕ} {a : Point 2 → ℝ}
  {F : Critical.Spacing → SpinConfiguration 2 → SpinField.Field 2}

section Graph
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
  {w V : I → ℝ} {D D' : Finset I} {d : ℝ}

/-- The moment of a mark on one cell from a bound on every pair of endpoints. -/
theorem time_cell (hw : 0 ≤ w) (hwD : ∀ i ∉ D, w i = 0) (hV : 0 ≤ V) (hd : 0 ≤ d) (hVd : V ≤ d • flat D') (m : ℕ)
    {K : I → ℝ} (hK : 0 ≤ K) (h : ∀ a, ∀ b ∈ D, Marked.total g 1 a b (fun r =>
      ENNReal.ofReal (Marked.stay D' r^m)) ≤ ENNReal.ofReal (K a)) :
    powerTime g w V 1 m ≤ d^m*((∑ b, w b)*∑ a, w a*K a) := by
  have hf := Marks.ensemble_finite g hw 1
  have hm : Measurable fun r : I → ℝ => ENNReal.ofReal (dose V 1 r^m) :=
    ((Marks.dose_cont V 1).pow m).measurable.ennreal_ofReal
  have hs : 0 ≤ ∑ a, w a*K a := Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (hK a)
  have hs' : 0 ≤ ∑ b, w b := Finset.sum_nonneg fun b _ => hw b
  have hr : 0 ≤ d^m*((∑ b, w b)*∑ a, w a*K a) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hr,powerTime,ofReal_integral_eq_lintegral_ofReal
    (f := fun r => dose V 1 r^m) (Marks.ensemble_integrable g hw 1 ((Marks.dose_cont V 1).pow m))
    ((Marks.ensemble_bound g w 1).mono fun r hr => pow_nonneg (Marks.dose_nonneg hV hr.2) m),
    ensemble_one g w hm,window]
  have ht (a b : I) (hb : b ∈ D) : Marked.total g 1 a b (fun r => ENNReal.ofReal (dose V 1 r^m)) ≤
      ENNReal.ofReal (d^m*K a) := by
    have hm' : Measurable fun r : I → ℝ => ENNReal.ofReal (Marked.stay D' r^m) := by
      unfold Marked.stay
      fun_prop
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_right (h a b hb) _)
    rw [Marked.law_total g 1 a b hm,Marked.law_total g 1 a b hm',← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((Marked.law_bound g a b (q := 1) (by exact zero_le_one)).mono fun t ht => ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← mul_pow]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Marks.dose_nonneg hV ht.2) ?_ m)
    have := dose_le hVd one_pos ht.2
    rwa [mul_one,Marked.unitTime,div_one] at this
  calc _ ≤ ∑ a, ENNReal.ofReal (w a)*∑ b, ENNReal.ofReal (w b)*ENNReal.ofReal (d^m*K a) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_right (Finset.sum_le_sum fun b _ => ?_) _
        by_cases hb : b ∈ D
        · exact mul_le_mul_right (ht a b hb) _
        · rw [hwD b hb,ENNReal.ofReal_zero,zero_mul,zero_mul]
    _ = _ := by
      have e (a : I) : ENNReal.ofReal (w a)*∑ b, ENNReal.ofReal (w b)*ENNReal.ofReal (d^m*K a) =
          ENNReal.ofReal (w a*((∑ b, w b)*(d^m*K a))) := by
        rw [ENNReal.ofReal_mul (hw a),ENNReal.ofReal_mul hs',ENNReal.ofReal_sum_of_nonneg fun b _ => hw b,
          Finset.sum_mul]
      simp only [e]
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (hw a) (mul_nonneg hs'
        (mul_nonneg (by positivity) (hK a)))]
      congr 1
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
end Graph

/-- The moments of one order on all cells of a small macroscopic size have a small sum. -/
theorem grain_sum_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hw : Scope ν η P) (hη : 0 < η) (hη' : η < 1/8) (ha : Bump a M L) (hM' : 0 ≤ M') (R : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ᶠ n in atTop, P n → ∀ᶠ Λ in atTop,
      ∀ ψ : Site → Point 2 → ℝ, (∀ z, 0 ≤ ψ z) → (∀ z X, ψ z X ≤ M') →
        (∀ z X, ψ z X ≠ 0 → ∀ k, |(2:ℝ)^j*X k-z k| ≤ R) →
        ∑ z ∈ box (L*2^j), powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n a))
          (inside Λ (mark ν n (ψ z))) 1 m ≤ ε := by
  obtain ⟨ρ,C₁,hρ,hρ',hC₁,h₁⟩ := duration_le_on hν hw hη hη'
  obtain ⟨m,C,hm,hg,hC,hgrain⟩ := grain hν hρ hρ'
  obtain ⟨s,hs⟩ : ∃ s : ℕ, 2*R < 2^s := ⟨2*R,Nat.lt_two_pow_self⟩
  let L₂ := L+R+2^s
  obtain ⟨J,hJ⟩ : ∃ J : ℕ, L₂ ≤ 2^J := ⟨L₂,Nat.lt_two_pow_self.le⟩
  obtain ⟨K,hK,harm⟩ := arm_bound hν hη.le (ha.enlarge le_rfl (show L ≤ L₂ by omega))
  have hM := ha.scale_nonneg
  let S₀ := M*(2*(L:ℝ)+1)^3
  have hS₀ : 0 ≤ S₀ := by positivity
  let y := 3-(3-ρ)*m
  have hy : y < 0 := by linarith only [hg]
  let θ := (2:ℝ)^y
  have hθ₀ : 0 ≤ θ := by positivity
  have hθ : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hy
  let A := (((2*(L:ℝ)+1)*2^s)^3)*(S₀*(C*K)*(M'*C₁)^m)
  have hA : 0 ≤ A := by positivity
  refine ⟨m,hm,fun ε hε => ?_⟩
  obtain ⟨k₀,hk₀⟩ := (Metric.tendsto_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ).const_mul A)) ε hε
  refine ⟨s+k₀,fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, j = s+k := ⟨j-s,by omega⟩
  have hk := hk₀ k (by omega)
  rw [mul_zero,Real.dist_eq,sub_zero] at hk
  filter_upwards [h₁,harm,eventually_ge_atTop (s+k)] with n hn hn' hnk hsel
  have hselected := hw.selected n hsel
  obtain ⟨l,rfl⟩ : ∃ l, n = l+k := ⟨n-k,by omega⟩
  filter_upwards [pristine_one hν 0 (l+k+J)] with Λ ⟨h0,hf,hp⟩ ψ hψ hψ' hsup
  let G := freeGraph betaChi_pos.le Λ
  let w := inside Λ (leg ν (l+k) a)
  let D := observedSites Λ (frame 0 (l+k+J))
  let U := markUnit ν (l+k)
  have hU : 0 < U := markUnit_pos hν _
  have hU' := legUnit_pos hν (l+k)
  have hax := Threshold.axial_pos hν (2^(l+k))
  have hsq : 0 < Real.sqrt (axial ν (2^(l+k))) := Real.sqrt_pos.mpr hax
  have hp₀ : (0:ℝ) < 2^(l+k) := by positivity
  have hw : 0 ≤ w := fun x => leg_nonneg hν ha x.val
  let g := l-s
  have hl : l = s+g := by omega
  -- the lattice cell of one window
  let o (z : Site) : Site := fun i => (z i-R)*2^g
  have hdur : Relative.duration ν ρ l ≤ C₁*U*((2:ℝ)^k)^(-(3-ρ)) := by
    have h₂ := duration_shrink (ν := ν) (ρ := ρ) l k
    have h₃ := hn hsel 0
    rw [add_zero,pow_zero,one_pow,one_mul] at h₃
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact h₂.trans h₃
  have hdur₀ := (Relative.duration_pos hν ρ l).le
  have cell (z : Site) (hz : z ∈ box (L*2^(s+k))) : powerTime G w (inside Λ (mark ν (l+k) (ψ z))) 1 m ≤
      S₀*(C*K)*(M'*C₁)^m*(((2:ℝ)^k)^(-(3-ρ)))^m := by
    let D' := observedSites Λ (block (o z) l)
    have hz' (i : Fin 3) : -((L*2^(s+k):ℕ):ℤ) ≤ z i ∧ z i ≤ ((L*2^(s+k):ℕ):ℤ) := by
      have := mem_box_norm.mp hz
      have h₂ := (norm_le_pi_norm z i).trans this
      rw [Int.norm_eq_abs] at h₂
      have h₃ := abs_le.mp h₂
      exact ⟨by exact_mod_cast h₃.1,by exact_mod_cast h₃.2⟩
    have hpow : (2:ℤ)^l = 2^s*2^g := by rw [hl,pow_add]
    have hpow' : (2:ℤ)^(l+k) = 2^(s+k)*2^g := by rw [hl]; ring
    have hs' : (2*R:ℤ) < 2^s := by exact_mod_cast hs
    have hg₀ : (0:ℤ) < 2^g := by positivity
    have inbox {x : Site} (hx : x ∈ block (o z) l) : x ∈ box (L₂*2^(l+k)) := by
      rw [block,Encounter.mem_cube] at hx
      refine mem_box_norm.mpr ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_)
      obtain ⟨x₁,x₂⟩ := hx i
      obtain ⟨z₁,z₂⟩ := hz' i
      have g₁ : (1:ℤ) ≤ 2^(s+k) := one_le_pow₀ (by norm_num)
      have g₂ : (1:ℤ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have e₁ : (o z i) = (z i-R)*2^g := rfl
      have e₂ : ((2^l:ℕ):ℤ) = 2^s*2^g := by rw [← hpow]; push_cast; rfl
      have e₃ : ((L₂*2^(l+k):ℕ):ℤ) = ((L:ℤ)+R+2^s)*(2^(s+k)*2^g) := by
        rw [← hpow']; push_cast; rfl
      push_cast at z₁ z₂
      rw [e₁] at x₁ x₂
      rw [e₂] at x₂
      have k₁ : -((L:ℤ)*2^(s+k)*2^g) ≤ z i*2^g := by
        have := mul_le_mul_of_nonneg_right z₁ hg₀.le; linarith only [this]
      have k₂ : z i*2^g ≤ (L:ℤ)*2^(s+k)*2^g := mul_le_mul_of_nonneg_right z₂ hg₀.le
      have k₃ : (R:ℤ)*2^g ≤ R*(2^(s+k)*2^g) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hg₀.le g₁) (by positivity)
      have k₄ : (2:ℤ)^s*2^g ≤ 2^s*(2^(s+k)*2^g) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hg₀.le g₁) (by positivity)
      have k₅ : (0:ℤ) ≤ 2^s*(2^(s+k)*2^g) := by positivity
      have k₆ : (0:ℤ) ≤ R*2^g := by positivity
      have : |x i| ≤ ((L₂*2^(l+k):ℕ):ℤ) := by
        rw [e₃]
        exact abs_le.mpr ⟨by linarith only [x₁,k₁,k₃,k₅],by linarith only [x₂,k₂,k₄,k₆,mul_nonneg (Nat.cast_nonneg R : (0:ℤ) ≤ R) (by positivity : (0:ℤ) ≤ 2^(s+k)*2^g)]⟩
      rw [Int.norm_eq_abs]
      exact_mod_cast this
    have hbig : block (o z) l ⊆ frame 0 (l+k+J) := fun x hx => by
      have h₂ := mem_box_norm.mp (inbox hx)
      refine frame_mem.mpr fun i => ?_
      have h₃ := (norm_le_pi_norm x i).trans h₂
      rw [Int.norm_eq_abs] at h₃
      have h₄ : |x i| ≤ ((L₂*2^(l+k):ℕ):ℤ) := by exact_mod_cast h₃
      have h₅ : L₂*2^(l+k) < 16*2^(l+k+J) := by
        have : L₂*2^(l+k) ≤ 2^J*2^(l+k) := Nat.mul_le_mul_right _ hJ
        have h₆ : 0 < 2^J*2^(l+k) := by positivity
        rw [pow_add _ (l+k) J,mul_comm (2^(l+k)) (2^J)]
        omega
      have h₇ : ((L₂*2^(l+k):ℕ):ℤ) < ((16*2^(l+k+J):ℕ):ℤ) := by exact_mod_cast h₅
      rw [Pi.zero_apply,sub_zero]
      have := abs_le.mp h₄
      exact ⟨by linarith only [this.1,h₇],by linarith only [this.2,h₇]⟩
    have hVd : inside Λ (mark ν (l+k) (ψ z)) ≤ (M'/U) • flat D' := fun x => by
      rw [Pi.smul_apply,smul_eq_mul]
      by_cases hx : ψ z (point (l+k) x.val) = 0
      · change ψ z (point (l+k) x.val)/U ≤ _
        rw [hx,zero_div]
        exact mul_nonneg (by positivity) (flat_nonneg D' x)
      have hxD : x ∈ D' := by
        rw [mem_observedSites,block,Encounter.mem_cube]
        intro i
        have h₂ := hsup z _ hx i
        rw [point_apply] at h₂
        have e : (2:ℝ)^(s+k)*((x.val i:ℝ)/2^(l+k))-z i = ((x.val i:ℝ)-z i*2^g)/2^g := by
          rw [hl]; field_simp; ring
        rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^g),div_le_iff₀ (by positivity)] at h₂
        have h₃ : |x.val i-z i*2^g| ≤ (R:ℤ)*2^g := by exact_mod_cast h₂
        obtain ⟨h₄,h₅⟩ := abs_le.mp h₃
        have e₂ : ((2^l:ℕ):ℤ) = 2^s*2^g := by rw [← hpow]; push_cast; rfl
        have h₆ := mul_lt_mul_of_pos_right hs' hg₀
        change (z i-R)*2^g ≤ _ ∧ _ < (z i-R)*2^g+_
        rw [e₂]
        exact ⟨by linarith only [h₄],by linarith only [h₅,h₆]⟩
      rw [flat,ite_eq_left hxD,mul_one]
      exact div_le_div_of_nonneg_right (hψ' z _) hU.le
    have hwD (x : ↥Λ) (hx : x ∉ D) : w x = 0 := by
      by_contra hne
      refine hx ((mem_observedSites _ _ _).mpr (ha.in_frame ((show L ≤ L₂ by omega).trans hJ) (v := l+k)
        fun h₀ => hne ?_))
      change a (point (l+k) x.val)/_ = 0
      rw [h₀,zero_div]
    have hsc := (scale_pos hν ρ m l).le
    have hcell := time_cell (g := G) (V := inside Λ (mark ν (l+k) (ψ z))) hw hwD
      (fun x => div_nonneg (hψ z _) hU.le) (by positivity) hVd m
      (K := fun a => C*Relative.scale ν ρ m l*∑ x ∈ D', response G 1 a x)
      (fun a => mul_nonneg (mul_nonneg hC.le hsc) (Finset.sum_nonneg fun x _ => response_nonneg ..))
      fun a b hb => hgrain h0 hp (lifted_points hf) hbig a b hb
    have hS : ∑ b, w b ≤ S₀/Real.sqrt (axial ν (2^(l+k))) := by
      refine (weight_sum ha hU').trans_eq ?_
      rw [legUnit]
      change _ = M*(2*(L:ℝ)+1)^3/_
      field_simp
    have hrow (x : ↥Λ) (hx : x ∈ D') : ∑ a, w a*response G 1 a x ≤ K*Real.sqrt (axial ν (2^(l+k))) := by
      refine le_trans ?_ (hn' hselected x.val (inbox ((mem_observedSites _ _ _).mp hx)))
      have hsum : Summable fun y => leg ν (l+k) a y*twoPoint ν (y-x.val) :=
        summable_of_ne_finset_zero (s := box (L*2^(l+k))) fun y hy => by rw [leg_zero ha.support hy,zero_mul]
      refine le_trans ?_ (hsum.sum_le_tsum Λ fun y _ => mul_nonneg (leg_nonneg hν ha y) (twoPoint_nonneg hν _))
      rw [← Finset.sum_coe_sort Λ]
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hw y)
      rw [response_comm]
      exact response_le_twoPoint hν le_rfl x y
    have hcard : (D'.card:ℝ) ≤ ((2:ℝ)^l)^3 := by
      rw [← block_card (o z) l]
      refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn Subtype.val (fun x hx =>
        (mem_observedSites _ _ _).mp hx) fun _ _ _ _ h => Subtype.ext h)
    have hsum : ∑ a, w a*(C*Relative.scale ν ρ m l*∑ x ∈ D', response G 1 a x) ≤
        C*Relative.duration ν ρ l^m*(K*Real.sqrt (axial ν (2^(l+k)))) := by
      calc _ = C*Relative.scale ν ρ m l*∑ x ∈ D', ∑ a, w a*response G 1 a x := by
            rw [Finset.sum_comm,Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]; ring
        _ ≤ C*Relative.scale ν ρ m l*(((2:ℝ)^l)^3*(K*Real.sqrt (axial ν (2^(l+k))))) := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hrow).trans ?_) (mul_nonneg hC.le hsc)
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by rw [← scale_mul]; ring
    refine hcell.trans ?_
    have hs₀ : 0 ≤ ∑ b, w b := Finset.sum_nonneg fun b _ => hw b
    calc _ ≤ (M'/U)^m*(S₀/Real.sqrt (axial ν (2^(l+k)))*(C*Relative.duration ν ρ l^m*(K*Real.sqrt (axial ν (2^(l+k)))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hS hsum ?_ (by positivity)) (by positivity)
          exact Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (mul_nonneg (mul_nonneg hC.le hsc)
            (Finset.sum_nonneg fun x _ => response_nonneg ..))
      _ = S₀*(C*K)*(M'*(Relative.duration ν ρ l/U))^m := by
          rw [show M'*(Relative.duration ν ρ l/U) = M'/U*Relative.duration ν ρ l by ring,mul_pow]
          field_simp
      _ ≤ S₀*(C*K)*(M'*(C₁*((2:ℝ)^k)^(-(3-ρ))))^m := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hM') m)
            (by positivity)
          rw [div_le_iff₀ hU]
          exact hdur.trans_eq (by ring)
      _ = _ := by rw [← mul_assoc M',mul_pow (M'*C₁)]; ring
  have hcount : ((box (L*2^(s+k))).card:ℝ) ≤ ((2*(L:ℝ)+1)*2^s)^3*((2:ℝ)^k)^3 := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    push_cast
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have : (1:ℝ) ≤ 2^(s+k) := one_le_pow₀ (by norm_num)
    rw [mul_assoc,← pow_add]
    linarith only [this]
  calc _ ≤ ∑ z ∈ box (L*2^(s+k)), S₀*(C*K)*(M'*C₁)^m*(((2:ℝ)^k)^(-(3-ρ)))^m := Finset.sum_le_sum cell
    _ ≤ ((2*(L:ℝ)+1)*2^s)^3*((2:ℝ)^k)^3*(S₀*(C*K)*(M'*C₁)^m*(((2:ℝ)^k)^(-(3-ρ)))^m) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = A*θ^k := by
      have e : ((2:ℝ)^k)^3*(((2:ℝ)^k)^(-(3-ρ)))^m = θ^k := by
        have hb : (0:ℝ) ≤ 2 := by norm_num
        rw [← Real.rpow_natCast (2:ℝ) k,← Real.rpow_mul hb,← Real.rpow_natCast _ 3,← Real.rpow_mul hb,
          ← Real.rpow_natCast _ m,← Real.rpow_mul hb,← Real.rpow_add (by norm_num),← Real.rpow_natCast _ k,
          ← Real.rpow_mul hb]
        congr 1
        push_cast
        ring
      rw [← e]
      ring
    _ ≤ ε := (le_abs_self _).trans hk.le

theorem grain_sum (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8) (ha : Bump a M L) (hM' : 0 ≤ M') (R : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ᶠ n in atTop, Selected ν η n → ∀ᶠ Λ in atTop,
      ∀ ψ : Site → Point 2 → ℝ, (∀ z, 0 ≤ ψ z) → (∀ z X, ψ z X ≤ M') →
        (∀ z X, ψ z X ≠ 0 → ∀ k, |(2:ℝ)^j*X k-z k| ≤ R) →
        ∑ z ∈ box (L*2^j), powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n a))
          (inside Λ (mark ν n (ψ z))) 1 m ≤ ε :=
  grain_sum_on hν (Scope.of_vanishing hν hF hW hη hη') hη hη' ha hM' R

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
