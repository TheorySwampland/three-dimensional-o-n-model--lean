module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodProduct
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Riemann
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Lower

/-! The formula of one mark in the free state, from the product form of two legs at one double. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge.Chain.Lattice (Bump smear smear_sum integrand cross_kernel crossLabel vertex armLabel)
open Bridge.Chain.Local (World Forked magnet uniform_cross ae_ne)
open Harmonic (Limit.Joint)
open Harmonic.Spatial (point index)
open Height.Wave (Space)
open State Full
open Qualification (amplitude amplitude_pos)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α r M : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {n L : ℕ}
  {a b : Point 2 → ℝ} {f g φ : Space → ℝ}


/-- A window of space read in sup norm coordinates. -/
def flatten (f : Space → ℝ) (X : Point 2) : ℝ := f (WithLp.toLp 2 X)

theorem flatten_continuous (hf : Window f r) : Continuous (flatten f) :=
  hf.continuous.comp (PiLp.continuous_toLp 2 _)

theorem flatten_bump (hf : Window f r) (hr : r ≤ L) : ∃ C : ℝ, 0 < C ∧ ∀ M, C ≤ M → Bump (flatten f) M L := by
  obtain ⟨C,hC,hc⟩ := hf.capped
  refine ⟨C,hC,fun M hM => ⟨fun X => hf.nonneg _,fun X => (hc _).trans hM,fun X hX => ?_⟩⟩
  by_contra h
  exact hX (hf.outside _ ((hr.trans_lt (not_le.mp h)).trans_le (flat_le (WithLp.toLp 2 X))))

/-- The word of two legs at one double as a double sum. -/
theorem cross_sum (hν : IsFreeBoundaryState betaChi ν) (hA : Bump a M L) (hB : Bump b M L) (n : ℕ) (z : Site) :
    smear ν n ![a,b] crossLabel (fun _ => z) = (((2:ℝ)^n)^6*(axial ν (2^n)*amplitude ν (2^n)))⁻¹ *
      ∑ x ∈ box (L*2^n), ∑ y ∈ box (L*2^n), a (point n x)*(b (point n y)*vertex ν x y z) := by
  have hp (k : Fin 2) : Bump (![a,b] k) M L := by fin_cases k; exacts [hA,hB]
  have hc := cross_kernel hν (2^n)
  rw [smear_sum hp,← Finset.sum_product' (f := fun x y => a (point n x)*(b (point n y)*vertex ν x y z))]
  have h : ∑ x ∈ Fintype.piFinset (fun _ : Fin 2 => box (L*2^n)), integrand ν n ![a,b] crossLabel (fun _ => z) x =
      ∑ p ∈ box (L*2^n) ×ˢ box (L*2^n), a (point n p.1)*(b (point n p.2)*vertex ν p.1 p.2 z)/(axial ν (2^n)*amplitude ν (2^n)) := by
    refine Finset.sum_nbij' (fun x => (x 0,x 1)) (fun p => ![p.1,p.2]) ?_ ?_ ?_ ?_ ?_
    · exact fun x hx => Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hx 0,Fintype.mem_piFinset.mp hx 1⟩
    · intro p hp
      refine Fintype.mem_piFinset.mpr fun k => ?_
      fin_cases k
      exacts [(Finset.mem_product.mp hp).1,(Finset.mem_product.mp hp).2]
    · intro x _
      funext k
      fin_cases k <;> rfl
    · exact fun p _ => rfl
    · intro x _
      rw [integrand,hc,Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
  rw [h,← Finset.sum_div,Fintype.card_fin,mul_inv,div_eq_inv_mul,← mul_assoc]
  congr 2
  rw [inv_pow,← pow_mul]

theorem crossing_smear (hν : IsFreeBoundaryState betaChi ν) (hA : Bump (flatten f) M 8) (hB : Bump (flatten g) M 8) (n : ℕ) :
    crossing ν n φ f g/(((2:ℝ)^n)^9*(axial ν (2^n)*amplitude ν (2^n))) =
      (∑ z ∈ box (8*2^n), φ (place n 0 z)*(smear ν n ![flatten f,flatten g] crossLabel (fun _ => z)/2))/((2:ℝ)^n)^3 := by
  have hA' := Threshold.axial_pos hν (2^n)
  have hB' := amplitude_pos hν (2^n)
  rw [crossing,Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [cross_sum hν hA hB]
  have h : ∑ x ∈ box (8*2^n), ∑ y ∈ box (8*2^n), φ (place n 0 z)*(f (place n 0 x)*g (place n 0 y)*(vertex ν x y z/2)) =
      φ (place n 0 z)/2*∑ x ∈ box (8*2^n), ∑ y ∈ box (8*2^n), flatten f (point n x)*(flatten g (point n y)*vertex ν x y z) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [flatten,← place_point]
    ring
  rw [h]
  field_simp

theorem Core.joined_mark {U : Space → ℝ} (h : Core U) (α : ℝ) {s t : ℝ} (hφ : Window φ r) (hf : Window f s) (hg : Window g t) :
    joined U α [φ] f g = α⁻¹*∫ x, φ x*pot U g x*pot U f x := by
  rw [joined,perm_one,tail_cons,tail_nil,h.symmetric hf (h.mark hφ hg)]

/-- The leg potential in the coordinates of the lattice points. -/
theorem pot_magnet (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (α : ℝ) (f : Space → ℝ)
    (x : Space) : Full.pot (potential α (green ν v)) f x = α*magnet ν 𝒰 v (flatten f) x.ofLp := by
  have he : Full.pot (potential α (green ν v)) f x = ∫ Y : Point 2, α*(green ν v (Y-x.ofLp)*flatten f Y) := by
    rw [Full.pot,← flat_integral]
    refine integral_congr_ae (.of_forall fun Y => ?_)
    have hh := green_even h hη hη' (WithLp.toLp 2 Y-x)
    rw [zero_sub,neg_sub] at hh
    change α*lift (green ν v) (x-WithLp.toLp 2 Y)*_ = _
    rw [hh,mul_assoc]
    rfl
  rw [he,integral_const_mul,magnet]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_ne x.ofLp] with Y hY
  have hs := h.same (g := (𝒰:Filter ℕ)) (h := id) (tendsto_id'.mpr h𝒰) (Harmonic.Pair.labels .magnetic)
    (Harmonic.Pair.distinct (sub_ne_zero.mpr hY))
  change green ν v (Y-x.ofLp)*flatten f Y = _
  rw [mul_comm]
  congr 1
  exact hs.symm

theorem magnet_continuous (W : World ν η 𝒰 v) (ha : Continuous a) (hA : Bump a M L) : Continuous (magnet ν 𝒰 v a) :=
  Bridge.Chain.Local.moving_point (s := fun i x => smear ν (v i) (fun _ : Unit => a) armLabel fun _ => x) W.joint.grows
    fun _ _ hx => Bridge.Chain.Local.site_leg W ha hA hx

theorem magnet_nonneg (W : World ν η 𝒰 v) (ha : Continuous a) (hA : Bump a M L) (X : Point 2) : 0 ≤ magnet ν 𝒰 v a X :=
  ge_of_tendsto (Bridge.Chain.Local.site_leg W ha hA (Harmonic.Spatial.grid_limit W.joint.grows (tendsto_const_nhds (x := X))))
    (.of_forall fun _ => Bridge.Chain.Local.smear_nonneg W.joint.free (fun _ => hA.nonneg) _ _)

/-- The formula of one mark in the free state. -/
theorem free_formula (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop)
    (W : World ν η 𝒰 v) (hα : 0 < α) (hT : Forked ν 𝒰 v α) : Full.Free ν v 𝒰 (potential α (green ν v)) α := by
  intro φ f g hφ hf hg
  have hν := h.free
  obtain ⟨C₁,hC₁,h₁⟩ := flatten_bump (L := 8) hf (by norm_num)
  obtain ⟨C₂,hC₂,h₂⟩ := flatten_bump (L := 8) hg (by norm_num)
  have hA := h₁ _ (le_max_left C₁ C₂)
  have hB := h₂ _ (le_max_right C₁ C₂)
  have ha := flatten_continuous hf
  have hb := flatten_continuous hg
  let P (X : Point 2) : ℝ := α*(magnet ν 𝒰 v (flatten f) X*magnet ν 𝒰 v (flatten g) X)
  have hPc : Continuous P := ((magnet_continuous W ha hA).mul (magnet_continuous W hb hB)).const_mul α
  have hP₀ (X : Point 2) : 0 ≤ P X := mul_nonneg hα.le (mul_nonneg (magnet_nonneg W ha hA X) (magnet_nonneg W hb hB X))
  have hw : Window (fun x : Space => φ x*P x.ofLp) 8 :=
    ⟨hφ.continuous.mul (hPc.comp (PiLp.continuous_ofLp 2 _)),fun x => mul_nonneg (hφ.nonneg x) (hP₀ _),
      fun x hx => by rw [hφ.outside x hx,zero_mul]⟩
  have hv : joined (potential α (green ν v)) α [φ] f g = ∫ x : Space, φ x*P x.ofLp := by
    rw [← joined_punch,Core.joined_mark (core_green h hη hη' hα) α hφ hf hg,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e (f : Space → ℝ) : Full.pot (punch (potential α (green ν v))) f x = Full.pot (potential α (green ν v)) f x :=
      congrFun (tail_punch (potential α (green ν v)) [] f) x
    simp only [e,pot_magnet h hη hη' h𝒰,P]
    field_simp
  rw [hv]
  have l₁ := (window_volume h.grows hw (L := 8) (by norm_num)).mono_left h𝒰
  have l₂ := (window_volume h.grows hφ (L := 8) (by norm_num)).mono_left h𝒰
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let K := |∫ x, φ x|+1
  have hK : 0 < K := by positivity
  filter_upwards [Metric.tendsto_nhds.mp l₁ (ε/2) (half_pos hε),l₂.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))),
    uniform_cross W hT ha hb hA hB 8 (div_pos hε hK)] with i i₁ i₂ i₃
  rw [crossing_smear hν hA hB]
  have hs : (0:ℝ) < ((2:ℝ)^(v i))^3 := by positivity
  have hd : |(∑ z ∈ box (8*2^(v i)), φ (place (v i) 0 z)*(smear ν (v i) ![flatten f,flatten g] crossLabel (fun _ => z)/2))/((2:ℝ)^(v i))^3-
      (∑ z ∈ box (8*2^(v i)), φ (place (v i) 0 z)*P (place (v i) 0 z).ofLp)/((2:ℝ)^(v i))^3| ≤ ε/2 := by
    rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hs]
    have hh : |∑ z ∈ box (8*2^(v i)), (φ (place (v i) 0 z)*(smear ν (v i) ![flatten f,flatten g] crossLabel (fun _ => z)/2)-
        φ (place (v i) 0 z)*P (place (v i) 0 z).ofLp)| ≤ ε/K/2*∑ z ∈ box (8*2^(v i)), φ (place (v i) 0 z) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
      rw [← mul_sub,abs_mul,abs_of_nonneg (hφ.nonneg _),mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hφ.nonneg _)
      have hz' : ‖point (v i) z‖ ≤ 8 := by
        rw [Harmonic.Volume.snap_norm,div_le_iff₀ (by positivity)]
        have := Critical.mem_box_norm.mp hz
        push_cast at this
        exact this
      have h₃ := i₃ z hz'
      rw [place_point,WithLp.ofLp_toLp]
      have e : smear ν (v i) ![flatten f,flatten g] crossLabel (fun _ => z)/2-P (point (v i) z) =
          (smear ν (v i) ![flatten f,flatten g] crossLabel (fun _ => z)-2*α*(magnet ν 𝒰 v (flatten f) (point (v i) z)*
            magnet ν 𝒰 v (flatten g) (point (v i) z)))/2 := by simp only [P]; ring
      rw [e,abs_div,abs_of_pos (two_pos (α := ℝ))]
      exact div_le_div_of_nonneg_right h₃ zero_le_two
    refine (div_le_div_of_nonneg_right hh hs.le).trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left i₂.le (by positivity)).trans_eq ?_
    change ε/K/2*K = _
    field_simp
  have ht := dist_triangle ((∑ z ∈ box (8*2^(v i)), φ (place (v i) 0 z)*(smear ν (v i) ![flatten f,flatten g] crossLabel (fun _ => z)/2))/((2:ℝ)^(v i))^3)
    ((∑ z ∈ box (8*2^(v i)), φ (place (v i) 0 z)*P (place (v i) 0 z).ofLp)/((2:ℝ)^(v i))^3) (∫ x : Space, φ x*P x.ofLp)
  rw [← Real.dist_eq] at hd
  linarith only [ht,hd,i₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
