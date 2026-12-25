module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Scale

/-! The three-point function with one far end averaged over an annulus,
twoplane/average.md (1). The bound at a near distance only uses the same bound at much
shorter distances, with a power of the constant which is less than one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Growth hiding Exchange
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The feedback with a root of the constant closes. -/
theorem absorb {a b Z : ℝ} {m : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 2 ≤ m) (hZ : 1 ≤ Z)
    (h : (a + b) ^ 2 ≤ Z) : a + b * Z ^ (1 / (m:ℝ)) ≤ Z := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : Z ^ (1 / (m:ℝ)) ≤ √Z := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hZ (one_div_le_one_div_of_le two_pos hm')
  have h₂ : 1 ≤ √Z := Real.one_le_sqrt.mpr hZ
  have h₃ : a + b ≤ √Z := Real.le_sqrt_of_sq_le h
  calc a + b * Z ^ (1 / (m:ℝ)) ≤ a * √Z + b * √Z :=
        add_le_add (le_mul_of_one_le_right ha h₂) (mul_le_mul_of_nonneg_left h₁ hb)
    _ = (a + b) * √Z := by ring
    _ ≤ √Z * √Z := mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _)
    _ = Z := Real.mul_self_sqrt (by linarith)

/-- The ordinary labels on the annulus. -/
theorem annulus_total (p : Profile i j ν) {D : ℕ} (hD : 1 ≤ D) (s : ℕ) :
    ∑ v ∈ annulus D s, charge i j 1 ν v ≤ 343 * (D:ℝ) ^ 3 * axial i j ν (D / 4) := by
  refine (Finset.sum_le_card_nsmul _ _ (axial i j ν (D / 4)) fun v hv => ?_).trans ?_
  · refine (p.axis_le _).trans (p.anti ?_)
    have := (mem_annulus.mp hv).1
    omega
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_annulus hD s) (p.pos _).le

/-- The far end seen from the origin becomes the far end of a chain through `-y`. -/
theorem turn_sum (h : BoundaryState β ν) (p : Profile i j ν) {s t D : ℕ} (y : Site)
    (hs : radius y + t ≤ s) :
    ∑ v ∈ annulus D s, triple i j ν 0 v y ≤ ∑ v ∈ annulus D t, triple i j ν (-y) 0 v := by
  have he (v : Site) : triple i j ν 0 v y = triple i j ν (-y) 0 (v - y) := by
    rw [triple_translate h.stationary (-y) 0 (v - y),triple_comm,
      show v - y - -y = v by abel,show (0:Site) - -y = y by abel]
  have hsub : (annulus D s).image (fun v => v - y) ⊆ annulus D t :=
    Finset.image_subset_iff.mpr fun v hv => annulus_shift hv hs
  have hi : ∑ v ∈ (annulus D s).image (fun v => v - y), triple i j ν (-y) 0 v =
      ∑ v ∈ annulus D s, triple i j ν (-y) 0 (v - y) :=
    Finset.sum_image fun _ _ _ _ h => sub_left_injective h
  rw [Finset.sum_congr rfl fun v _ => he v,← hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => p.triple_nonneg _ _ _

/-- The double labels close to an axis point, seen from the annulus. -/
theorem ring_sum (h : BoundaryState β ν) (p : Profile i j ν) {r s t D : ℕ} {E : Finset Site}
    (hE : ∀ y ∈ E, -y ∈ ring r) (hs : 2 * r + t ≤ s) :
    ∑ y ∈ E, ∑ v ∈ annulus D s, triple i j ν 0 v y ≤
      ∑ q ∈ ring r, ∑ v ∈ annulus D t, triple i j ν q 0 v := by
  have h₁ : ∑ y ∈ E, ∑ v ∈ annulus D s, triple i j ν 0 v y ≤
      ∑ y ∈ E, ∑ v ∈ annulus D t, triple i j ν (-y) 0 v := by
    refine Finset.sum_le_sum fun y hy => turn_sum h p y ?_
    have := (mem_ring.mp (hE y hy)).1
    rw [radius_neg] at this
    omega
  have h₂ : ∑ q ∈ E.image (fun y => -y), ∑ v ∈ annulus D t, triple i j ν q 0 v =
      ∑ y ∈ E, ∑ v ∈ annulus D t, triple i j ν (-y) 0 v :=
    Finset.sum_image fun _ _ _ _ h => neg_injective h
  have hsub : E.image (fun y => -y) ⊆ ring r := Finset.image_subset_iff.mpr hE
  rw [← h₂] at h₁
  exact h₁.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ => Finset.sum_nonneg fun _ _ => p.triple_nonneg _ _ _)

/-- The triangle inequality for an auxiliary label, summed over its place and the far end. -/
theorem triangle_sum (e : Growth.Exchange i j ν) (p : Profile i j ν) {E V : Finset Site} {u : Site}
    {g n F : ℝ} (hg : ∀ y ∈ E, g ≤ charge i j 1 ν y) (hF : ∀ y ∈ E, triple i j ν 0 u y ≤ F)
    (hn : charge i j 1 ν u ≤ n) :
    (E.card : ℝ) * (g * ∑ v ∈ V, triple i j ν 0 u v) ≤
      2 * ((∑ v ∈ V, charge i j 1 ν v) * (E.card * F)) +
        2 * (n * ∑ y ∈ E, ∑ v ∈ V, triple i j ν 0 v y) := by
  calc (E.card : ℝ) * (g * ∑ v ∈ V, triple i j ν 0 u v)
      = ∑ y ∈ E, ∑ v ∈ V, g * triple i j ν 0 u v := by
        simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    _ ≤ ∑ y ∈ E, ∑ v ∈ V, (2 * (charge i j 1 ν v * F) + 2 * (n * triple i j ν 0 v y)) := by
        refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun v _ => ?_
        have ht := e.triangle p 0 u v y
        rw [sub_zero,sub_zero,sub_zero] at ht
        refine (mul_le_mul_of_nonneg_right (hg y hy) (p.triple_nonneg _ _ _)).trans (ht.trans ?_)
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF y hy)
          (p.charge_nonneg v)) two_pos.le) (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hn (p.triple_nonneg _ _ _)) two_pos.le)
    _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
          ← Finset.sum_mul]
        ring

/-- The arithmetic of one step. `B`, `Bs` are the smoothed amplitudes at the auxiliary and
at the near distance, `g`, `gs` the ordinary axial values, `n` the number of auxiliary sites. -/
theorem far_arith {n g gs B Bs A C K U ε r Q W z z' : ℝ} (hn : 0 < n) (hg : 0 < g) (hgs : 0 < gs)
    (hgg : gs ≤ g) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hU : 0 ≤ U) (hε : 0 < ε)
    (hQ : 0 ≤ Q) (hz : 0 ≤ z) (hz' : 0 ≤ z')
    (hcard : (ε * r) ^ 3 ≤ n) (hpay : B * √gs ≤ A * Bs * √g)
    (h : n * (g / 2 * W) ≤ 2 * (Q * (n * (C * B * (√gs * √g)))) +
      2 * (gs * (Q * (K * (z * z' * ((2 * r) ^ 3 * (U * B))))))) :
    W ≤ (4 * C * A + 32 * K * U * A / ε ^ 3 * z * z') * (Q * Bs) := by
  have sg : √g * √g = g := Real.mul_self_sqrt hg.le
  have ss : √gs * √gs = gs := Real.mul_self_sqrt hgs.le
  have hp₁ : B * (√gs * √g) ≤ A * Bs * g := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hpay (Real.sqrt_nonneg _)).trans_eq ?_
    rw [mul_assoc,sg]
  have hp₂ : gs * B ≤ A * Bs * g := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hgg) (Real.sqrt_nonneg gs)) hB).trans hp₁)
    rw [ss,mul_comm]
  have hr₃ : r ^ 3 ≤ n / ε ^ 3 := by
    rw [le_div_iff₀ (by positivity),← mul_pow,mul_comm]
    exact hcard
  have hgB : 0 ≤ gs * B := mul_nonneg hgs.le hB
  have hm : n * (g / 2) * W ≤ n * (g / 2) *
      ((4 * C * A + 32 * K * U * A / ε ^ 3 * z * z') * (Q * Bs)) := by
    rw [mul_assoc]
    refine h.trans ?_
    calc _ = 2 * Q * n * C * (B * (√gs * √g)) +
          16 * Q * K * U * (z * z') * (r ^ 3 * (gs * B)) := by ring
      _ ≤ 2 * Q * n * C * (A * Bs * g) +
          16 * Q * K * U * (z * z') * (n / ε ^ 3 * (A * Bs * g)) :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul hr₃ hp₂ hgB (by positivity)) (by positivity))
      _ = _ := by ring
  exact le_of_mul_le_mul_left hm (by positivity)

/-- One step of the induction, with explicit feedback. -/
theorem far_step (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ (a b : ℝ) (m s₀ : ℕ), 0 ≤ a ∧ 0 ≤ b ∧ 2 ≤ m ∧ ∀ (s : ℕ) (Z : ℝ), s₀ ≤ s → 1 ≤ Z →
      (∀ t, 1 ≤ t → t < s → Far i j ν ρ Z t) → Far i j ν ρ (a + b * Z ^ (1 / (m:ℝ))) s := by
  have p := profile h hij
  have q := reflected_estimate h hij
  have e := Product.exchange hij h
  obtain ⟨c,hc,hs⟩ := select p q hρ (le_refl (2 * ρ))
  obtain ⟨M,A,hM,-,hA,hs⟩ := hs 0 0
  obtain ⟨ε₀,hε₀,hn⟩ := p.near c
  let ε := min ε₀ (1/2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  obtain ⟨C₁,hC₁,h₁⟩ := triple_pair h hij hρ
  obtain ⟨m,ho,hm,-,hg⟩ := QuantumFieldTheory.SpinField.NonGaussian.NearLeg.exists_order hρ' 0
  obtain ⟨A₂,U,hA₂,hU,h₂⟩ := far_load h hij hρ m
  obtain ⟨K,hK,h₃⟩ := Chain.chain_first (ρ := ρ) ho hm hg
  let C₃ := C₁ * (2:ℝ) ^ ρ * √c
  have hC₃ : 0 ≤ C₃ := by positivity
  let a := 343 * (4 * C₃ * A)
  let b := 343 * (32 * K * U * A / ε ^ 3 * A₂ ^ (1 / (m:ℝ)))
  refine ⟨a,b,m,64 * M,by positivity,by positivity,by omega,fun s Z hs₀ hZ ih u hu D hD => ?_⟩
  obtain ⟨r,hr,-,-⟩ := hs s hs₀
  have hlow := hr.low
  have hhigh := hr.high
  have hZ₀ : 0 < Z := one_pos.trans_le hZ
  have hr₀ : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hD₁ : 1 ≤ D := by omega
  have hDr : (0:ℝ) < D := by exact_mod_cast hD₁
  let δ := ⌊ε * r⌋₊
  have hδ : (δ:ℝ) ≤ ε * r := Nat.floor_le (by positivity)
  have hδ₂ : 2 * δ ≤ r := by
    have : (δ:ℝ) ≤ 1 / 2 * r := hδ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr₀.le)
    have : (2 * δ : ℝ) ≤ r := by linarith
    exact_mod_cast this
  let E := cube (axis r) δ
  have hEy {y : Site} (hy : y ∈ E) : r ≤ 2 * radius y ∧ radius y ≤ 2 * r := by
    have h₄ := mem_cube.mp hy
    have h₅ := radius_triangle (axis r) y 0
    have h₆ := radius_add (y - axis r) (axis r)
    rw [radius_comm (axis r) y,sub_zero,sub_zero,radius_axis] at h₅
    rw [sub_add_cancel,radius_axis] at h₆
    omega
  have hcard : (ε * r) ^ 3 ≤ (E.card : ℝ) := by
    rw [card_cube]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have := Nat.lt_floor_add_one (ε * r)
    change ε * r < δ + 1 at this
    have : (0:ℝ) ≤ δ := Nat.cast_nonneg _
    linarith
  have hE₀ : (0:ℝ) < E.card := (by positivity : (0:ℝ) < (ε * r) ^ 3).trans_le hcard
  have hgr := p.pos r
  have hgs := p.pos s
  have hB := p.envelope_pos (ρ := ρ) (by omega : 1 ≤ r)
  let Q := 343 * (D:ℝ) ^ 3 * axial i j ν (D / 4)
  have hQ : 0 < Q := by have := p.pos (D / 4); positivity
  have hGy {y : Site} (hy : y ∈ E) : axial i j ν r / 2 ≤ charge i j 1 ν y := by
    have h₄ := hn r (y - axis r) (by omega) hr.ratio (by
      have h₅ : (radius (y - axis r) : ℝ) ≤ δ := by exact_mod_cast mem_cube.mp hy
      exact h₅.trans (hδ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr₀.le)))
    rwa [add_sub_cancel] at h₄
  -- the near double label
  have near {y : Site} (hy : y ∈ E) : triple i j ν 0 u y ≤
      C₃ * envelope i j ν ρ r * (√(axial i j ν s) * √(axial i j ν r)) := by
    obtain ⟨hy₁,hy₂⟩ := hEy hy
    have h₄ := h₁ 0 u y (by rw [sub_zero,hu]; omega) (by rw [sub_zero]; omega)
    rw [sub_zero,sub_zero,hu,min_eq_right (by omega)] at h₄
    refine h₄.trans ?_
    have h₅ := envelope_near p hρ (a := radius y) (b := r) (k := 2) (by omega) (by omega) hy₁
      (by norm_num)
    have h₆ : √(axial i j ν (radius y)) ≤ √c * √(axial i j ν r) := by
      rw [← Real.sqrt_mul hc.le]
      exact Real.sqrt_le_sqrt ((p.anti (by omega)).trans hr.ratio)
    calc _ ≤ C₁ * ((2:ℕ) ^ ρ * envelope i j ν ρ r) *
          (√(axial i j ν s) * (√c * √(axial i j ν r))) := by gcongr
      _ = _ := by unfold C₃; push_cast; ring
  -- the chain between the origin and the annulus
  have hchain := h₃ hij h (h₂ r s D Z hlow hhigh hD hZ fun t ht ht' => ih t ht (by omega))
  rw [show (∑ x ∈ ring r, ∑ p' ∈ ({0} : Finset Site) ×ˢ annulus D (s - 2 * r),
      share i j ν D * triple i j ν x p'.1 p'.2) = share i j ν D *
        ∑ x ∈ ring r, ∑ t ∈ annulus D (s - 2 * r), triple i j ν x 0 t by
    simp only [Finset.sum_product,Finset.sum_singleton,Finset.mul_sum]] at hchain
  have hshare : share i j ν D = Q⁻¹ := rfl
  rw [hshare,inv_mul_le_iff₀ hQ] at hchain
  have hfar := (ring_sum (D := D) (s := s) (t := s - 2 * r) h p (E := E) (fun y hy => by
    rw [mem_ring,radius_neg]; exact ⟨(hEy hy).2,(hEy hy).1⟩) (by omega)).trans hchain
  have hsum := triangle_sum (V := annulus D s) (n := axial i j ν s) e p (fun y hy => hGy hy)
    (fun y hy => near hy) (hu ▸ p.axis_le u)
  have hsum' := hsum.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (annulus_total p hD₁ s) (by positivity)) two_pos.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfar hgs.le) two_pos.le))
  rw [Real.mul_rpow hA₂.le hZ₀.le,Nat.cast_mul,Nat.cast_ofNat] at hsum'
  refine (far_arith hE₀ hgr hgs (p.anti (by omega)) hB.le hC₃ hK.le hU.le hε hQ.le
    (Real.rpow_nonneg hA₂.le _) (Real.rpow_nonneg hZ₀.le _) hcard
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (p.anti (Nat.div_le_self _ 4))) hB.le).trans
      hr.pay) hsum').trans_eq ?_
  unfold a b
  ring

/-- The three-point function averaged over a far annulus, average.md (1). -/
theorem far_average (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ t, 1 ≤ t → Far i j ν ρ Z t := by
  have p := profile h hij
  have e := Product.exchange hij h
  obtain ⟨a,b,m,s₀,ha,hb,hm,hstep⟩ := far_step h hij hρ hρ'
  have hb₁ := p.double_pos 1
  let S := 1372 * ((s₀:ℝ) ^ ρ / double i j ν 1)
  let Z := max 1 (max S ((a + b) ^ 2))
  have hZ : 1 ≤ Z := le_max_left _ _
  refine ⟨Z,hZ,fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht
  have hB := p.envelope_pos (ρ := ρ) ht
  by_cases hs : s₀ ≤ t
  · intro u hu D hD
    refine (hstep t Z hs hZ (fun t' h₁ h₂ => ih t' h₂ h₁) u hu D hD).trans ?_
    have := p.pos (D / 4)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact absorb ha hb hm hZ ((le_max_right _ _).trans (le_max_right _ _))
  · intro u hu D hD
    have hg := p.pos (D / 4)
    have h₁ : 1 ≤ (s₀:ℝ) ^ ρ / double i j ν 1 * envelope i j ν ρ t := by
      rw [div_mul_eq_mul_div,one_le_div hb₁]
      refine (Profile.envelope_floor ht).trans (mul_le_mul_of_nonneg_right ?_ hB.le)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : t ≤ s₀)) hρ
    calc ∑ v ∈ annulus D t, triple i j ν 0 u v
        ≤ ∑ v ∈ annulus D t, 4 * charge i j 1 ν v := by
          refine Finset.sum_le_sum fun v _ => (e.triple_le p 0 u v).trans ?_
          rw [sub_zero,sub_zero]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_of_le_one_left (p.charge_nonneg v) ((p.axis_le u).trans (p.le_one _))
      _ ≤ 4 * (343 * (D:ℝ) ^ 3 * axial i j ν (D / 4)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (annulus_total p (by omega) t) (by norm_num)
      _ = 1372 * ((D:ℝ) ^ 3 * axial i j ν (D / 4)) * 1 := by ring
      _ ≤ 1372 * ((D:ℝ) ^ 3 * axial i j ν (D / 4)) *
            ((s₀:ℝ) ^ ρ / double i j ν 1 * envelope i j ν ρ t) := by gcongr
      _ = S * ((D:ℝ) ^ 3 * axial i j ν (D / 4) * envelope i j ν ρ t) := by unfold S; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
