module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TimedCell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Quiet

/-! High moments of the time in a small cell at arrival states. The order of the moment beats the number of the cells, so the sum over all cells vanishes with their size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold Relative Bridge Bridge.Prediction
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Relative.Probe (frame lifted_points)
open Bridge.Chain.Marks (lag measurable_lag)
open NearLeg (width)
open Bridge.Arm (retract retract_val)
open Qualification (amplitude amplitude_pos)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p ρ K K₁ F C C₁ : ℝ} {M m n k l : ℕ} {S : Arrival} {κ f φ : Space → ℝ}


/-- One moment order which beats the number of small cells, with its bound for every endpoint of the panel. -/
theorem state_grain (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ p) (hρ' : p < 3) :
    ∃ (m : ℕ) (C : ℝ), 2 ≤ m ∧ 3 < (3-p)*m ∧ 0 < C ∧
    ∀ {Λ : Finset Site} {D : Finset ↥Λ} {q : ↥Λ → ℝ} {o o' : Site} {i i' : ℕ}, (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 →
      Pristine ν q D → points D = block o i → block o' i' ⊆ block o i → ∀ a, ∀ b ∈ D,
        Marked.total (freeGraph betaChi_pos.le Λ) q a b (fun r =>
          ENNReal.ofReal (Marked.stay (observedSites Λ (block o' i')) r^m)) ≤
          ENNReal.ofReal (C*Relative.scale ν p m i'*∑ x ∈ observedSites Λ (block o' i'),
            response (freeGraph betaChi_pos.le Λ) q a x) := by
  obtain ⟨m,hm,hm',_,hg⟩ := NearLeg.exists_order hρ' 3
  obtain ⟨n,hn,hn'⟩ := exists_stride (ρ := p) (m := m) (sub_pos.mpr hg)
  obtain ⟨s⟩ := parameter hν hρ hρ' m n
  obtain ⟨C,hC⟩ := exists_ratio hν hn' (s.k+2) (3*s.coefficient)
  have hC₀ := hC.pos
  refine ⟨m,C*(8*C),by omega,hg,by positivity,?_⟩
  intro Λ D q o o' i i' h0 hq hQ h he hb a b hbD
  let G := freeGraph betaChi_pos.le Λ
  let μ := Relative.family G q a (retract h0)
  let _ : ∀ t, IsFiniteMeasure (μ t) := fun t => Marked.law_finite _ _ _ hq
  have hA : block o' i' ⊆ points D := by rwa [he]
  have hsub : block o' i' ⊆ Λ := fun x hx => points_mem (hA hx)
  have hrates := s.rates hν hρ (h.flow hq hQ h0 a) (h.interior hν hQ h0) hm
  have hfirst := hrates.first hν hρ' hC (by omega) hn
  have hbt : b.val ∈ points D := Finset.mem_image_of_mem _ hbD
  have hp := (hrates (8*C) (by linarith only [hC₀]) hfirst b.val hbt).iterate hC (by omega) hn (by positivity) hA
  have hret : retract h0 b.val = b := Subtype.ext (retract_val h0 b.property)
  have hμ : μ b.val = Marked.law G q a b := by
    change Marked.law G q a (retract h0 b.val) = _
    rw [hret]
  rw [show Relative.family (freeGraph betaChi_pos.le Λ) q a (retract h0) b.val = Marked.law G q a b
    from hμ] at hp
  rw [total_power hq hQ h0,lifted_points hsub]
  refine ENNReal.ofReal_le_ofReal (hp.trans_eq ?_)
  congr 1
  have hs := points_sum h0 (observedSites Λ (block o' i')) (fun t => response G q a t)
  rw [lifted_points hsub] at hs
  rw [← hs]
  exact Finset.sum_congr rfl fun x _ => Marked.law_real _ _ _ hq

/-- The moment of the time in one cell between two local windows. -/
theorem cell_power (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) (hρ : ρ < 16) (hS : S.Ready M n) (hC : 0 < C) (hK : 0 ≤ K)
    (hK₁ : 0 ≤ K₁) (hF : 0 ≤ F)
    (hw : width ν p n ≤ C₁*amplitude ν (2^n)) (hkl : l+k = n) {o' : Site}
    (hg : ∀ a, ∀ b ∈ S.panel n, Marked.total S.graph S.q a b (fun r => ENNReal.ofReal (Marked.stay (observedSites S.box (block o' l)) r^m)) ≤
      ENNReal.ofReal (C*Relative.scale ν p m l*∑ x ∈ observedSites S.box (block o' l), response S.graph S.q a x))
    (hκ : Window κ ρ) (hf : Window f ρ) (hfF : ∀ x, f x ≤ F) (hφK : ∀ x, φ x ≤ K)
    (hφ : ∀ x : ↥S.box, φ (place n S.o x.val) ≠ 0 → x.val ∈ block o' l)
    (hone : ∀ y ∈ observedSites S.box (block o' l), (medium hν n S hS.intact.nonneg).one κ S.q y ≤ K₁) :
    final S.graph ((medium hν n S hS.intact.nonneg).spot κ) [] ((medium hν n S hS.intact.nonneg).raw f)
      (fun r => lag ((medium hν n S hS.intact.nonneg).mark φ) S.q r^m) S.q ≤
        ENNReal.ofReal (32^3*F*(C*K₁)*(K*C₁)^m*(((2:ℝ)^k)^(-(3-p)))^m) := by
  let N := medium hν n S hS.intact.nonneg
  let D' := observedSites S.box (block o' l)
  let U := ((2:ℝ)^n)^3*amplitude ν (2^n)
  have hq := hS.intact.nonneg
  have hQ := hS.intact.upper
  have hb := amplitude_pos hν (2^n)
  have hA := Threshold.axial_pos hν (2^n)
  have hv : (0:ℝ) < ((2:ℝ)^n)^3 := by positivity
  have hU : 0 < U := by positivity
  have hsc := (scale_pos hν p m l).le
  have hd₀ := (duration_pos hν p l).le
  let R (a : ↥S.box) : ℝ := ∑ x ∈ D', response S.graph S.q a x
  have hR (a : ↥S.box) : 0 ≤ R a := Finset.sum_nonneg fun x _ => response_nonneg ..
  let P := (K/U)^m*(C*Relative.scale ν p m l)
  have hP : 0 ≤ P := by positivity
  have hmeas : Measurable fun r : ↥S.box → ℝ => lag (N.mark φ) S.q r^m := (measurable_lag _ _).pow_const m
  -- the time in the cell is at most the number of its sites times the unit
  have hlag (r : ↥S.box → ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ S.q) : lag (N.mark φ) S.q r^m ≤
      ENNReal.ofReal ((K/U)^m)*ENNReal.ofReal (Marked.stay D' r^m) := by
    have hs : 0 ≤ Marked.stay D' r := Finset.sum_nonneg fun x _ => sub_nonneg.mpr ((h₁ x).trans (hQ x))
    have h₂ : lag (N.mark φ) S.q r ≤ ENNReal.ofReal (K/U*Marked.stay D' r) := by
      rw [lag,Marked.stay,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (f := fun x => K/U*(1-r x)) fun x _ =>
        mul_nonneg (div_nonneg hK hU.le) (sub_nonneg.mpr (show r x ≤ (1:ℝ) from (h₁ x).trans (hQ x)))]
      rw [← Finset.sum_subset (Finset.subset_univ D')]
      · refine Finset.sum_le_sum fun x _ => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hφK _) hU.le))
          (ENNReal.ofReal_le_ofReal (sub_le_sub_right (hQ x) _))
      · intro x _ hx
        have : φ (place n S.o x.val) = 0 := by
          by_contra h
          exact hx ((mem_observedSites _ _ _).mpr (hφ x h))
        change ENNReal.ofReal (φ (place n S.o x.val)/U)*_ = 0
        rw [this,zero_div,ENNReal.ofReal_zero,zero_mul]
    refine (pow_le_pow_left' h₂ m).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity),mul_pow,ENNReal.ofReal_mul (by positivity)]
  have hterm (a b : ↥S.box) : N.raw f b*∫⁻ t, lag (N.mark φ) S.q (t 0)^m ∂Marked.law S.graph S.q a b ≤
      N.raw f b*(ENNReal.ofReal P*ENNReal.ofReal (R a)) := by
    by_cases hfb : f (place n S.o b.val) = 0
    · change ENNReal.ofReal (f (place n S.o b.val))*_ ≤ ENNReal.ofReal (f (place n S.o b.val))*_
      rw [hfb,ENNReal.ofReal_zero,zero_mul,zero_mul]
    have hbD : b ∈ S.panel n := place_panel hρ (by
      by_contra hn
      exact hfb (hf.outside _ (not_le.mp hn)))
    refine mul_le_mul_right ?_ _
    have hms : Measurable fun r : ↥S.box → ℝ => ENNReal.ofReal (Marked.stay D' r^m) := by unfold Marked.stay; fun_prop
    have h := hg a b hbD
    rw [Marked.law_total _ _ _ _ hms] at h
    refine (lintegral_mono_ae ((Marked.law_bound S.graph a b hq).mono fun t ht => hlag (t 0) ht.1 ht.2)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hP]
    congr 1
    simp only [P,R,D']
    ring
  have hraw : ∑ b, N.raw f b ≤ ENNReal.ofReal (F*(32^3*((2:ℝ)^n)^3)) := by
    have hc := Calm.state_count hν hM hρ hS
    rw [← Finset.sum_subset (Finset.subset_univ (N.within ρ))]
    · have : ∑ b ∈ N.within ρ, N.raw f b ≤ ∑ _b ∈ N.within ρ, ENNReal.ofReal F :=
        Finset.sum_le_sum fun b _ => ENNReal.ofReal_le_ofReal (hfF _)
      refine this.trans ?_
      rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc hF)
    · intro b _ hb'
      change ENNReal.ofReal (f (N.place b)) = 0
      rw [hf.outside _ (not_le.mp fun h => hb' (N.mem_within.mpr h)),ENNReal.ofReal_zero]
  have hspot : ∑ a, N.spot κ a*ENNReal.ofReal (R a) ≤ ENNReal.ofReal (((2:ℝ)^l)^3*K₁/((2:ℝ)^n)^3) := by
    have e (a : ↥S.box) : N.spot κ a*ENNReal.ofReal (R a) =
        ENNReal.ofReal (κ (place n S.o a.val)/((((2:ℝ)^n)^3)^2*axial ν (2^n))*R a) :=
      (ENNReal.ofReal_mul (div_nonneg (hκ.nonneg _) (by positivity))).symm
    have hsum : ∑ a, N.spot κ a*ENNReal.ofReal (R a) =
        ENNReal.ofReal (∑ a : ↥S.box, κ (place n S.o a.val)/((((2:ℝ)^n)^3)^2*axial ν (2^n))*R a) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (div_nonneg (hκ.nonneg _) (by positivity)) (hR a)]
      exact Finset.sum_congr rfl fun a _ => e a
    rw [hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : ∑ a : ↥S.box, κ (place n S.o a.val)/((((2:ℝ)^n)^3)^2*axial ν (2^n))*R a = (∑ x ∈ D', N.one κ S.q x)/((2:ℝ)^n)^3 := by
      simp only [R,Finset.mul_sum]
      rw [Finset.sum_comm,Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      change _ = (∑ a : ↥S.box, κ (place n S.o a.val)*response S.graph S.q a x)/(((2:ℝ)^n)^3*axial ν (2^n))/((2:ℝ)^n)^3
      rw [Finset.sum_div,Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp
    rw [h₁]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_sum hone).trans ?_) hv.le
    rw [Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK₁
    rw [← block_card o' l]
    exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn Subtype.val (fun x hx => (mem_observedSites _ _ _).mp hx)
      fun _ _ _ _ h => Subtype.ext h)
  rw [final_law _ hmeas]
  have hall : ∑ a, N.spot κ a*∑ b, N.raw f b*∫⁻ t, lag (N.mark φ) S.q (t 0)^m ∂Marked.law S.graph S.q a b ≤
      (∑ b, N.raw f b)*(ENNReal.ofReal P*∑ a, N.spot κ a*ENNReal.ofReal (R a)) := by
    refine (Finset.sum_le_sum fun a _ => mul_le_mul_right (Finset.sum_le_sum fun b _ => hterm a b) _).trans_eq ?_
    simp only [← Finset.sum_mul]
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine hall.trans ((mul_le_mul' hraw (mul_le_mul_right hspot _)).trans ?_)
  rw [← ENNReal.ofReal_mul hP,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdur : duration ν p l/U ≤ C₁*((2:ℝ)^k)^(-(3-p)) := by
    have h₂ := Bridge.Chain.Local.duration_shrink (ν := ν) (ρ := p) l k
    rw [hkl] at h₂
    have h₃ : duration ν p n ≤ C₁*U := by
      rw [duration]
      have := mul_le_mul_of_nonneg_left hw hv.le
      refine this.trans_eq ?_
      simp only [U]
      ring
    rw [div_le_iff₀ hU,Real.rpow_neg (by positivity),← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact h₂.trans h₃
  calc F*(32^3*((2:ℝ)^n)^3)*(P*(((2:ℝ)^l)^3*K₁/((2:ℝ)^n)^3))
      = 32^3*F*(C*K₁)*((K/U)^m*(Relative.scale ν p m l*((2:ℝ)^l)^3)) := by simp only [P]; field_simp
    _ = 32^3*F*(C*K₁)*(K*(duration ν p l/U))^m := by rw [mul_comm (Relative.scale ν p m l),scale_mul]; ring
    _ ≤ 32^3*F*(C*K₁)*(K*(C₁*((2:ℝ)^k)^(-(3-p))))^m := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdur hK) m) (by positivity)
    _ = _ := by rw [← mul_assoc K,mul_pow (K*C₁)]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
