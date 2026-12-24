module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Change

/-! For separated marks a reading at smaller radii is asymptotically at most the reading at full radii in any other large box. The legs are concentrated near the marks, where the potential of a leg is large. The ring of the two marks times the leg pair is then negligible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold Metric
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open State
open Full (window_volume)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α ρ ρ₁ δ d K B : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ}
  {S T : ℕ → Arrival} {G a b f κ φ ψ : Space → ℝ} {p p' u x y : Space}


/-- A small leg window around the point p. -/
def peak (d : ℝ) (p x : Space) : ℝ := max 0 (2*d-‖x-p‖)

theorem peak_continuous (d : ℝ) (p : Space) : Continuous (peak d p) :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)

theorem peak_near (h : peak d p x ≠ 0) : ‖x-p‖ < 2*d := by
  by_contra hn
  exact h (max_eq_left (by linarith only [not_lt.mp hn]))

theorem peak_window (h : ‖p‖+2*d ≤ ρ) : Window (peak d p) ρ :=
  ⟨peak_continuous d p,fun _ => le_max_left _ _,fun x hx => by
    by_contra hn
    have h₁ := peak_near hn
    have h₂ := norm_sub_norm_le x p
    linarith only [h,hx,h₁,h₂]⟩

theorem peak_mass (d : ℝ) (p : Space) : ∫ x, peak d p x = ∫ x, peak d 0 x := by
  rw [← integral_sub_right_eq_self (peak d 0) p]
  simp only [peak,sub_zero]

theorem peak_pos (hd : 0 < d) : 0 < ∫ x, peak d 0 x := by
  have hw : Window (peak d 0) (2*d) := peak_window (by rw [norm_zero,zero_add])
  refine hw.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (Order.Window.compact hw) hw.nonneg (x := 0) ?_
  rw [peak,sub_zero,norm_zero,sub_zero,max_eq_right (by positivity)]
  positivity

theorem pot_integrable (hG : Regular G) (hf : Window f ρ) (x : Space) : Integrable fun y => G (x-y)*f y := by
  have := (Order.Window.compact hf).convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hf.continuous hG.locally x
  exact this.congr (.of_forall fun y => mul_comm ..)

theorem peak_base (hd : 0 < d) (h : ‖p‖+2*d ≤ ρ) : Base (peak d p) ρ := ⟨peak_window h,by rw [peak_mass]; exact peak_pos hd⟩

/-- The potential of a peak is large near its centre. -/
theorem peak_high (hG : Regular G) (hK : ∀ x, x ≠ 0 → ‖x‖ ≤ 3*d → K ≤ G x) (hx : ‖x-p‖ ≤ d) :
    K*∫ x, peak d 0 x ≤ pot G (peak d p) x := by
  have hw : Window (peak d p) (‖p‖+2*d) := peak_window le_rfl
  rw [← peak_mass d p,← integral_const_mul]
  have hi := pot_integrable hG hw x
  refine integral_mono_ae ((Order.Window.integrable hw).const_mul K) hi ?_
  have hx' : ∀ᵐ y : Space, y ≠ x := measure_eq_zero_iff_ae_notMem.mp (measure_singleton x)
  filter_upwards [hx'] with y hy
  by_cases h : peak d p y = 0
  · simp only [h,mul_zero,le_refl]
  refine mul_le_mul_of_nonneg_right (hK _ (sub_ne_zero.mpr hy.symm) ?_) (hw.nonneg y)
  have h₁ := peak_near h
  have h₂ := norm_sub_le_norm_sub_add_norm_sub x p y
  rw [norm_sub_rev p y] at h₂
  linarith only [hx,h₁,h₂]

/-- The potential of a peak is bounded at a distance. -/
theorem peak_far (hG : Regular G) (hB : ∀ w, peak d p w ≠ 0 → G (u-w) ≤ B) : pot G (peak d p) u ≤ B*∫ x, peak d 0 x := by
  have hw : Window (peak d p) (‖p‖+2*d) := peak_window le_rfl
  rw [← peak_mass d p,← integral_const_mul]
  refine integral_mono (pot_integrable hG hw u) ((Order.Window.integrable hw).const_mul B) fun y => ?_
  by_cases h : peak d p y = 0
  · simp only [h,mul_zero,le_refl]
  · exact mul_le_mul_of_nonneg_right (hB y h) (hw.nonneg y)

theorem peak_pair (hG : Regular G) (hB : ∀ u w, peak d p u ≠ 0 → peak d p' w ≠ 0 → G (u-w) ≤ B) :
    ∫ u, peak d p u*pot G (peak d p') u ≤ B*(∫ x, peak d 0 x)^2 := by
  have hw : Window (peak d p) (‖p‖+2*d) := peak_window le_rfl
  have hw' : Window (peak d p') (‖p'‖+2*d) := peak_window le_rfl
  have hc := hG.pot_continuous hw'.continuous (Order.Window.compact hw')
  have hi : Integrable fun u => peak d p u*pot G (peak d p') u :=
    Order.Window.integrable (Order.Window.mul hw hc (hG.pot_nonneg hw'.nonneg))
  refine (integral_mono hi ((Order.Window.integrable hw).mul_const (B*∫ x, peak d 0 x)) fun u => ?_).trans_eq ?_
  · by_cases h : peak d p u = 0
    · simp only [h,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (peak_far hG fun w hw => hB u w h hw) (hw.nonneg u)
  · rw [integral_mul_const,peak_mass]
    ring

theorem mark_zero (N : Medium) : N.mark (fun _ => 0) = fun _ => 0 := by
  funext y
  rw [Medium.mark,zero_div,ENNReal.ofReal_zero]

theorem read_first_zero (N : Medium) (κ ψ f : Space → ℝ) : N.read (N.spot κ) [fun _ => 0,ψ] f = 0 := by
  simp [read_quad,quad,mark_zero]

theorem read_second_zero (N : Medium) (κ φ f : Space → ℝ) : N.read (N.spot κ) [φ,fun _ => 0] f = 0 := by
  simp [read_quad,quad,mark_zero]

theorem trade_le (hφ : ∀ x, 0 ≤ φ x) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 < D) (h₁ : ∀ x, φ x ≠ 0 → D ≤ pot G a x)
    (h₂ : ∀ x, φ x ≠ 0 → pot G κ x ≤ C) (x : Space) : trade G a κ φ x ≤ C/D*φ x := by
  by_cases h : φ x = 0
  · simp only [trade,h,zero_mul,mul_zero,le_refl]
  rw [trade,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hφ x)
  exact div_le_div₀ hC (h₂ x h) hD (h₁ x h)

theorem bulk_limit (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) {r : ℝ} {L : ℕ} (hr : r ≤ L) (ha : Window a r) (hb : Window b r)
    (hφ : Window φ r) (hψ : Window ψ r) : Below 𝒰 (fun i => ENNReal.ofReal (2*(((v i:ℝ)+1)⁻¹*(bulkOf (v i) L b*bulkOf (v i) L ψ*
      bulkOf (v i) L φ*bulkOf (v i) L a)))) fun _ => 0 := by
  have t (h : Space → ℝ) (hh : Window h r) := (window_volume hj.grows hh hr).mono_left h𝒰
  have t₀ : Tendsto (fun i => ((v i:ℝ)+1)⁻¹) (𝒰:Filter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp (hj.grows.mono_left h𝒰)))
  have h := (t₀.mul ((((t b hb).mul (t ψ hψ)).mul (t φ hφ)).mul (t a ha))).const_mul 2
  rw [zero_mul,mul_zero] at h
  refine below_zero.mpr ?_
  have := ENNReal.tendsto_ofReal h
  rwa [ENNReal.ofReal_zero] at this

/-- Marks near two separated points. The reading at smaller radii is at most the reading at full radii, up to a small multiple of the ring. -/
theorem cell_below (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hα : 0 ≤ α) (hG : Regular G)
    (hS : ∀ i, (S i).Wide (Faithful ν) (v i)) (hT : ∀ i, (T i).Wide (Faithful ν) (v i)) (hq : ∀ i, 0 ≤ (S i).q) (hQ : ∀ i, (S i).q ≤ 1)
    (FM : Flat 𝒰 (media hj.free v S hq) G α ρ) (FN : Flat 𝒰 (media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)) G α ρ)
    (SM : ∀ κ, Window κ ρ → Start 𝒰 (media hj.free v S hq) ρ fun i => (media hj.free v S hq i).spot κ)
    (SN : ∀ κ, Window κ ρ → Start 𝒰 (media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)) ρ
      fun i => (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).spot κ)
    (hκ : Window κ ρ) (hf : Window f ρ) (hφ : Window φ ρ) (hψ : Window ψ ρ) {K₀ e : ℝ} (hK₀ : 0 < K₀) (hd : 0 < d) (hK : 0 < K) (hB : 0 < B)
    (hp : ‖p‖+2*d ≤ ρ) (hp' : ‖p'‖+2*d ≤ ρ) (h₁ : ∀ x, x ≠ 0 → ‖x‖ ≤ 3*d → K ≤ G x)
    (h₂ : ∀ u w, peak d p u ≠ 0 → peak d p' w ≠ 0 → G (u-w) ≤ B) (k₁ : ∀ x, ‖x‖ ≤ ρ → pot G κ x ≤ K₀) (k₂ : ∀ x, ‖x‖ ≤ ρ → pot G f x ≤ K₀)
    (n₁ : ∀ x, φ x ≠ 0 → ‖x-p‖ ≤ d) (n₂ : ∀ x, ψ x ≠ 0 → ‖x-p'‖ ≤ d) (he : 2*B*K₀^2/K^2 ≤ e) :
    Below 𝒰 (fun i => (media hj.free v S hq i).read ((media hj.free v S hq i).spot κ) [φ,ψ] f)
      (fun i => (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).read
        ((media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).spot κ) [φ,ψ] f+
          ENNReal.ofReal e*ringOf (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i) φ ψ) := by
  have hν := hj.free
  let M := media hj.free v S hq
  let N := media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)
  let m := ∫ x, peak d 0 x
  have hm : 0 < m := peak_pos hd
  let a := peak d p
  let b := peak d p'
  have ha : Base a ρ := peak_base hd hp
  have hb : Base b ρ := peak_base hd hp'
  let φ' := trade G a κ φ
  let ψ' := trade G b f ψ
  have hφ' : Window φ' ρ := ha.trade_window hG hφ hκ.continuous (Order.Window.compact hκ) hκ.nonneg
  have hψ' : Window ψ' ρ := hb.trade_window hG hψ hf.continuous (Order.Window.compact hf) hf.nonneg
  let c := K₀/(K*m)
  have hc : 0 < c := by positivity
  have inside {g : Space → ℝ} (hg : Window g ρ) (x : Space) (hx : g x ≠ 0) : ‖x‖ ≤ ρ := by
    by_contra hn
    exact hx (hg.outside x (not_le.mp hn))
  have r₁ : ∀ x, φ' x ≤ c*φ x := trade_le hφ.nonneg hK₀.le (by positivity) (fun x hx => peak_high hG h₁ (n₁ x hx)) fun x hx => k₁ x (inside hφ x hx)
  have r₂ : ∀ x, ψ' x ≤ c*ψ x := trade_le hψ.nonneg hK₀.le (by positivity) (fun x hx => peak_high hG h₁ (n₂ x hx)) fun x hx => k₂ x (inside hψ x hx)
  -- the pair of the two legs
  have hpair : ∀ᶠ i in (𝒰:Filter ℕ), (N i).read ((N i).spot a) [] b ≤ ENNReal.ofReal (2*B*m^2) := by
    have ht := FN.plain hG ha.window hb.window
    have hl : ENNReal.ofReal (∫ x, a x*pot G b x) < ENNReal.ofReal (2*B*m^2) := by
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ((peak_pair hG h₂).trans_lt ?_)
      have : 0 < B*m^2 := by positivity
      linarith only [this]
    exact (ht.eventually (gt_mem_nhds hl)).mono fun i hi => hi.le
  obtain ⟨L,hL⟩ := exists_nat_ge ρ
  have hbulk := bulk_limit hj h𝒰 hL ha.window hb.window hφ' hψ'
  have near : Below 𝒰 (fun i => 4*(M i).read ((M i).spot a) [φ',ψ'] b)
      (fun i => 4*((N i).read ((N i).spot a) [φ',ψ'] b+ENNReal.ofReal e*ringOf (N i) φ ψ)) := by
    refine .drop (c := fun i => ENNReal.ofReal (2*(((v i:ℝ)+1)⁻¹*(bulkOf (v i) L b*bulkOf (v i) L ψ'*bulkOf (v i) L φ'*bulkOf (v i) L a)))) ?_ hbulk
    filter_upwards [hpair,h𝒰 (hj.grows.eventually (eventually_ge_atTop L))] with i i₁ i₂
    refine (read_near hν (hS i) (hT i) (hq i) (hQ i) ha.window hφ' hψ' hb.window hL i₂).trans (add_le_add_left ?_ _)
    rw [mul_add]
    refine add_le_add_right ?_ _
    refine (mul_le_mul' (ring_mono (N i) hc.le hc.le r₁ r₂) i₁).trans ?_
    have hh : ENNReal.ofReal c*ENNReal.ofReal c*ENNReal.ofReal (2*B*m^2) ≤ 4*ENNReal.ofReal e := by
      have h4 : (4:ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [← ENNReal.ofReal_mul hc.le,← ENNReal.ofReal_mul (by positivity),h4,← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcm : c*c*(2*B*m^2) = 2*B*K₀^2/K^2 := by simp only [c]; field_simp
      rw [hcm]
      have h₀ : 0 ≤ 2*B*K₀^2/K^2 := by positivity
      linarith only [he,h₀]
    calc ENNReal.ofReal c*ENNReal.ofReal c*ringOf (N i) φ ψ*ENNReal.ofReal (2*B*m^2)
        = ENNReal.ofReal c*ENNReal.ofReal c*ENNReal.ofReal (2*B*m^2)*ringOf (N i) φ ψ := mul_right_comm ..
      _ ≤ 4*ENNReal.ofReal e*ringOf (N i) φ ψ := mul_le_mul_left hh _
      _ = _ := mul_assoc ..
  have near' : Below 𝒰 (fun i => (M i).read ((M i).spot a) [φ',ψ'] b)
      (fun i => (N i).read ((N i).spot a) [φ',ψ'] b+ENNReal.ofReal e*ringOf (N i) φ ψ) := by
    have h := near.const_mul (C := 4⁻¹) (by simp)
    simpa only [← mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num : (4:ℝ≥0∞) ≠ ⊤),one_mul] using h
  have t₁ := (change_legs FM hG hα SM hκ hf ha hb hφ hψ).1
  have t₂ := (change_legs FN hG hα SN hκ hf ha hb hφ hψ).2
  exact t₁.trans (near'.trans (t₂.add (.refl _)))

/-- The ring of two separated marks is bounded. -/
theorem ring_bounded (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (W : Bridge.Chain.Local.World ν η 𝒰 v)
    (hT : ∀ i, (T i).Wide (Faithful ν) (v i)) (hφ : Window φ ρ) (hψ : Window ψ ρ) (hδ : 0 < δ)
    (hsep : ∀ x y, φ x ≠ 0 → ψ y ≠ 0 → δ ≤ ‖x-y‖) : ∃ C : ℝ, ∀ᶠ i in (𝒰:Filter ℕ),
      ringOf (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i) φ ψ ≤ ENNReal.ofReal C := by
  have hν := hj.free
  obtain ⟨F,hF,hW⟩ := W.normal
  obtain ⟨C,hC,hc⟩ := Harmonic.Scale.control hν hF hW W.pos W.small
  let t := min (δ/2) 1
  have ht : 0 < t := lt_min (half_pos hδ) one_pos
  obtain ⟨K,hK,hk⟩ := Bridge.Chain.Lattice.separated_le hν hc hC ht (min_le_right _ _) (Fin 2)
  have r₁ := riemann_box hj h𝒰 hT hφ
  have r₂ := riemann_box hj h𝒰 hT hψ
  let A := |∫ x, φ x|+1
  let B := |∫ x, ψ x|+1
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  refine ⟨K*(A*B),?_⟩
  filter_upwards [h𝒰 (hj.grows.eventually hk),h𝒰 hj.selected,r₁.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))),
    r₂.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))] with i i₁ i₂ i₃ i₄
  have hv : (0:ℝ) < (2:ℝ)^(v i) := by positivity
  have hV : (0:ℝ) < ((2:ℝ)^(v i))^3 := by positivity
  have hb := Qualification.amplitude_pos hν (2^(v i))
  let q : Fin 2 → Harmonic.Label := ![.doublePlus,.doubleMinus]
  have hterm (x y : ↥(T i).box) : (φ (place (v i) (T i).o x.val)/(((2:ℝ)^(v i))^3*Qualification.amplitude ν (2^(v i))))*
      ((ψ (place (v i) (T i).o y.val)/(((2:ℝ)^(v i))^3*Qualification.amplitude ν (2^(v i))))*
        Bridge.Sector.residual (T i).graph 1 (Bridge.Occupation.double y) (Bridge.Occupation.double x)) ≤
      K*((φ (place (v i) (T i).o x.val)/((2:ℝ)^(v i))^3)*(ψ (place (v i) (T i).o y.val)/((2:ℝ)^(v i))^3)) := by
    by_cases hx : φ (place (v i) (T i).o x.val) = 0
    · simp only [hx,zero_div,zero_mul,mul_zero,le_refl]
    by_cases hy : ψ (place (v i) (T i).o y.val) = 0
    · simp only [hy,zero_div,zero_mul,mul_zero,le_refl]
    have h₁ : Bridge.Sector.residual (T i).graph 1 (Bridge.Occupation.double y) (Bridge.Occupation.double x) ≤
        K*Qualification.amplitude ν (2^(v i))^2 := by
      have hw := Bridge.Chain.Lattice.word_le hν q ![y,x]
      have e₁ : Bridge.Chain.Lattice.pos q ![y,x] = Bridge.Occupation.double y := by
        rw [Bridge.Chain.Lattice.pos,Fin.sum_univ_two,double_eq]
        change (2:ℕ)•Pi.single y 1+(0:ℕ)•Pi.single x 1 = _
        rw [two_nsmul,zero_smul,add_zero]
      have e₂ : Bridge.Chain.Lattice.neg q ![y,x] = Bridge.Occupation.double x := by
        rw [Bridge.Chain.Lattice.neg,Fin.sum_univ_two,double_eq]
        change (0:ℕ)•Pi.single y 1+(2:ℕ)•Pi.single x 1 = _
        rw [two_nsmul,zero_smul,zero_add]
      rw [e₁,e₂] at hw
      refine hw.trans ((i₁ i₂ (fun j => ((![y,x] : Fin 2 → ↥(T i).box) j).val) ?_ q).trans_eq ?_)
      · have hd : t*(2:ℝ)^(v i) ≤ dist y.val x.val := by
          have h₂ := hsep _ _ hx hy
          have h₃ : place (v i) (T i).o x.val-place (v i) (T i).o y.val = place (v i) 0 (x.val-y.val) := by
            ext j
            rw [PiLp.sub_apply,State.Arrival.place_flat,State.Arrival.place_flat,State.Arrival.place_flat,sub_zero]
            simp only [Pi.sub_apply,Int.cast_sub]
            ring
          rw [h₃] at h₂
          have h₄ := (h₂.trans (le_flat _))
          rw [Full.place_point,WithLp.ofLp_toLp,Harmonic.Volume.snap_norm] at h₄
          rw [dist_comm,dist_eq_norm]
          have h₅ : δ/2 ≤ ‖x.val-y.val‖/(2:ℝ)^(v i) := by linarith only [h₄]
          rw [le_div_iff₀ hv] at h₅
          exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hv.le).trans h₅
        intro j k hjk
        fin_cases j <;> fin_cases k
        · exact absurd rfl hjk
        · exact hd
        · rw [dist_comm]; exact hd
        · exact absurd rfl hjk
      · rw [Harmonic.norm,Harmonic.scale,Fin.prod_univ_two]
        change K*(Qualification.amplitude ν (2^(v i))*Qualification.amplitude ν (2^(v i))) = _
        ring
    have p₁ := hφ.nonneg (place (v i) (T i).o x.val)
    have p₂ := hψ.nonneg (place (v i) (T i).o y.val)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)).trans_eq ?_
    field_simp
  let N := media hν v (fun i => full (T i)) (fun i => full_nonneg (T i)) i
  have hr : ringOf N φ ψ = ENNReal.ofReal (∑ x : ↥(T i).box, ∑ y : ↥(T i).box, (φ (place (v i) (T i).o x.val)/(((2:ℝ)^(v i))^3*Qualification.amplitude ν (2^(v i))))*
      ((ψ (place (v i) (T i).o y.val)/(((2:ℝ)^(v i))^3*Qualification.amplitude ν (2^(v i))))*
        Bridge.Sector.residual (T i).graph 1 (Bridge.Occupation.double y) (Bridge.Occupation.double x))) := by
    have p₀ (x y : ↥(T i).box) : 0 ≤ Bridge.Sector.residual (T i).graph 1 (Bridge.Occupation.double y) (Bridge.Occupation.double x) :=
      Bridge.Sector.residual_nonneg ..
    have p₁ (x : ↥(T i).box) : 0 ≤ φ (place (v i) (T i).o x.val)/(((2:ℝ)^(v i))^3*Qualification.amplitude ν (2^(v i))) :=
      div_nonneg (hφ.nonneg _) (by positivity)
    have p₂ (x : ↥(T i).box) : 0 ≤ ψ (place (v i) (T i).o x.val)/(((2:ℝ)^(v i))^3*Qualification.amplitude ν (2^(v i))) :=
      div_nonneg (hψ.nonneg _) (by positivity)
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (p₁ x) (mul_nonneg (p₂ y) (p₀ x y))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (p₁ x) (mul_nonneg (p₂ y) (p₀ x y)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.ofReal_mul (p₁ x),ENNReal.ofReal_mul (p₂ y)]
    rfl
  change ringOf N φ ψ ≤ _
  rw [hr]
  refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y).trans ?_)
  simp only [← Finset.mul_sum,← Finset.sum_div]
  rw [← Finset.sum_mul,← Finset.sum_div]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hK])
  exact mul_le_mul i₃.le i₄.le (div_nonneg (Finset.sum_nonneg fun _ _ => hψ.nonneg _) hV.le) hA.le

/-- For separated marks the reading at smaller radii is asymptotically at most the reading at full radii in any other box. -/
theorem separated_below (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (W : Bridge.Chain.Local.World ν η 𝒰 v) (hα : 0 ≤ α)
    (hG : Regular G) (hS : ∀ i, (S i).Wide (Faithful ν) (v i)) (hT : ∀ i, (T i).Wide (Faithful ν) (v i)) (hq : ∀ i, 0 ≤ (S i).q)
    (hQ : ∀ i, (S i).q ≤ 1) (FM : Flat 𝒰 (media hj.free v S hq) G α ρ)
    (FN : Flat 𝒰 (media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)) G α ρ)
    (SM : ∀ κ, Window κ ρ → Start 𝒰 (media hj.free v S hq) ρ fun i => (media hj.free v S hq i).spot κ)
    (SN : ∀ κ, Window κ ρ → Start 𝒰 (media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)) ρ
      fun i => (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).spot κ)
    (hκ : Window κ ρ) (hf : Window f ρ) (hφ : Window φ ρ₁) (hψ : Window ψ ρ₁) (hρ : ρ₁ < ρ) (hδ : 0 < δ)
    (hsep : ∀ x y, φ x ≠ 0 → ψ y ≠ 0 → δ ≤ ‖x-y‖) :
    Below 𝒰 (fun i => (media hj.free v S hq i).read ((media hj.free v S hq i).spot κ) [φ,ψ] f)
      (fun i => (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).read
        ((media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).spot κ) [φ,ψ] f) := by
  classical
  let M := media hj.free v S hq
  let N := media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)
  obtain ⟨C,hC⟩ := ring_bounded hj h𝒰 W hT hφ hψ hδ hsep
  refine .absorb ENNReal.ofReal_ne_top hC fun ε hε hε' => ?_
  let e := ε.toReal
  have he : 0 < e := ENNReal.toReal_pos hε hε'
  obtain ⟨K₁,hK₁,k₁⟩ := hG.pot_bounded hκ.continuous (Order.Window.compact hκ) ρ
  obtain ⟨K₂,hK₂,k₂⟩ := hG.pot_bounded hf.continuous (Order.Window.compact hf) ρ
  let K₀ := max K₁ K₂
  have hK₀ : 0 < K₀ := lt_max_of_lt_left hK₁
  obtain ⟨B,hB,hb⟩ := hG.away (δ/2) (2*ρ) (half_pos hδ)
  -- the potential near the marks exceeds the level K
  let K := Real.sqrt (2*B*K₀^2/e)+1
  have hK : 0 < K := by positivity
  have hKe : 2*B*K₀^2/K^2 ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : 2*B*K₀^2/e ≤ K^2 := by
      have h₂ := Real.sq_sqrt (show 0 ≤ 2*B*K₀^2/e by positivity)
      have h₃ := Real.sqrt_nonneg (2*B*K₀^2/e)
      simp only [K]
      nlinarith only [h₂,h₃]
    rw [div_le_iff₀ he] at h₁
    linarith only [h₁]
  obtain ⟨δ₀,hδ₀,hk⟩ := hG.blow K
  let d := min (δ/12) (min (δ₀/3) ((ρ-ρ₁)/3))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by linarith only [hρ]))
  have d₁ : 12*d ≤ δ := by linarith only [min_le_left (δ/12) (min (δ₀/3) ((ρ-ρ₁)/3))]
  have d₂ : 3*d ≤ δ₀ := by linarith only [(min_le_right (δ/12) (min (δ₀/3) ((ρ-ρ₁)/3))).trans (min_le_left _ _)]
  have d₃ : 3*d ≤ ρ-ρ₁ := by linarith only [(min_le_right (δ/12) (min (δ₀/3) ((ρ-ρ₁)/3))).trans (min_le_right _ _)]
  obtain ⟨A,χ,hχ,hsum,hdiam⟩ := exists_cells hρ hd
  let χ' (p : Space) : Space → ℝ := if p ∈ A then χ p else fun _ => 0
  have hχ' (p x : Space) : 0 ≤ χ' p x := by
    by_cases hp : p ∈ A
    · simp only [χ',hp,ite_true]; exact (hχ p hp).nonneg x
    · simp only [χ',hp,ite_false,le_refl]
  let φ' (p : Space) (x : Space) : ℝ := φ x*χ' p x
  let ψ' (p : Space) (x : Space) : ℝ := ψ x*χ' p x
  have cell {g : Space → ℝ} (hg : Window g ρ₁) (x : Space) : ∑ p ∈ A, g x*χ' p x = g x := by
    rw [← Finset.mul_sum]
    have h : ∑ p ∈ A, χ' p x = cut ρ₁ ρ x := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun p hp => by simp only [χ',hp,ite_true]
    rw [h]
    by_cases hx : ‖x‖ ≤ ρ₁
    · rw [cut_one hρ hx,mul_one]
    · rw [hg.outside x (not_le.mp hx),zero_mul]
  have win {g : Space → ℝ} (hg : Window g ρ₁) (p : Space) (hp : p ∈ A) : Window (fun x => g x*χ' p x) ρ := by
    refine (Order.Window.mul hg ?_ (hχ' p)).mono hρ.le
    simp only [χ',hp,ite_true]
    exact (hχ p hp).continuous
  have hsN (i : ℕ) : ringOf (N i) φ ψ = ∑ p ∈ A, ∑ p' ∈ A, ringOf (N i) (φ' p) (ψ' p') :=
    ring_cells (N i) A (fun p x => mul_nonneg (hφ.nonneg x) (hχ' p x)) (fun p x => mul_nonneg (hψ.nonneg x) (hχ' p x)) (cell hφ) (cell hψ)
  have hrN (i : ℕ) : (N i).read ((N i).spot κ) [φ,ψ] f = ∑ p ∈ A, ∑ p' ∈ A, (N i).read ((N i).spot κ) [φ' p,ψ' p'] f :=
    read_cells (N i) A (fun p x => mul_nonneg (hφ.nonneg x) (hχ' p x)) (fun p x => mul_nonneg (hψ.nonneg x) (hχ' p x)) (cell hφ) (cell hψ)
  have hrM (i : ℕ) : (M i).read ((M i).spot κ) [φ,ψ] f = ∑ p ∈ A, ∑ p' ∈ A, (M i).read ((M i).spot κ) [φ' p,ψ' p'] f :=
    read_cells (M i) A (fun p x => mul_nonneg (hφ.nonneg x) (hχ' p x)) (fun p x => mul_nonneg (hψ.nonneg x) (hχ' p x)) (cell hφ) (cell hψ)
  have main : Below 𝒰 (fun i => ∑ p ∈ A, ∑ p' ∈ A, (M i).read ((M i).spot κ) [φ' p,ψ' p'] f)
      (fun i => ∑ p ∈ A, ∑ p' ∈ A, ((N i).read ((N i).spot κ) [φ' p,ψ' p'] f+ENNReal.ofReal e*ringOf (N i) (φ' p) (ψ' p'))) := by
    refine .sum A fun p hp => .sum A fun p' hp' => ?_
    by_cases z₁ : ∀ x, φ' p x = 0
    · refine .of_le (.of_forall fun i => ?_)
      have : φ' p = fun _ => 0 := funext z₁
      rw [this,read_first_zero]
      exact zero_le
    by_cases z₂ : ∀ x, ψ' p' x = 0
    · refine .of_le (.of_forall fun i => ?_)
      have : ψ' p' = fun _ => 0 := funext z₂
      rw [this,read_second_zero]
      exact zero_le
    obtain ⟨x₀,hx₀⟩ := not_forall.mp z₁
    obtain ⟨y₀,hy₀⟩ := not_forall.mp z₂
    have near {g : Space → ℝ} {p x : Space} (hp : p ∈ A) (h : g x*χ' p x ≠ 0) : ‖x-p‖ < d := by
      have h' := right_ne_zero_of_mul h
      simp only [χ',hp,ite_true] at h'
      exact hdiam p hp x h'
    have place' {g : Space → ℝ} (hg : Window g ρ₁) {p x : Space} (hp : p ∈ A) (h : g x*χ' p x ≠ 0) : ‖p‖+2*d ≤ ρ := by
      have h₁ := near hp h
      have h₂ : ‖x‖ ≤ ρ₁ := by
        by_contra hn
        exact left_ne_zero_of_mul h (hg.outside x (not_le.mp hn))
      have h₃ := norm_sub_norm_le p x
      rw [norm_sub_rev] at h₃
      linarith only [h₁,h₂,h₃,d₃]
    have q₁ := place' hφ hp hx₀
    have q₂ := place' hψ hp' hy₀
    refine cell_below hj h𝒰 hα hG hS hT hq hQ FM FN SM SN hκ hf (win hφ p hp) (win hψ p' hp') hK₀ hd hK hB q₁ q₂
      (fun x h₀ hx => hk x h₀ (hx.trans d₂)) (fun u w hu hw => ?_) (fun x hx => (k₁ x hx).trans (le_max_left _ _))
      (fun x hx => (k₂ x hx).trans (le_max_right _ _)) (fun x hx => (near hp hx).le) (fun x hx => (near hp' hx).le) hKe
    have w₁ := peak_near hu
    have w₂ := peak_near hw
    refine hb _ ?_ ?_
    · have h₁ := hsep x₀ y₀ (left_ne_zero_of_mul hx₀) (left_ne_zero_of_mul hy₀)
      have h₂ := near hp hx₀
      have h₃ := near hp' hy₀
      have h₄ : x₀-y₀ = (x₀-p)-(u-p)+(u-w)+(w-p')-(y₀-p') := by abel
      have h₅ : ‖x₀-y₀‖ ≤ ‖x₀-p‖+‖u-p‖+‖u-w‖+‖w-p'‖+‖y₀-p'‖ := by
        rw [h₄]
        refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)) _)) _)
      linarith only [h₁,h₂,h₃,h₅,w₁,w₂,d₁]
    · have h₁ := norm_sub_norm_le u p
      have h₂ := norm_sub_norm_le w p'
      linarith only [norm_sub_le u w,h₁,h₂,w₁,w₂,q₁,q₂]
  have hee : ENNReal.ofReal e = ε := ENNReal.ofReal_toReal hε'
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,hee] at main
  change Below 𝒰 (fun i => (M i).read ((M i).spot κ) [φ,ψ] f) fun i => (N i).read ((N i).spot κ) [φ,ψ] f+ε*ringOf (N i) φ ψ
  simp only [hrM,hrN,hsN]
  exact main

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
