module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Bound

/-! A common high moment controls the times in all smaller blocks
in a chart. The order of this moment compensates for the number of
blocks when they shrink. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

section

open MeasureTheory Filter Set QFTInfra.Foundation NonGaussian Threshold Relative Bridge
open Long.Cone.Order (final final_law)
open Relative.Probe (frame)
open Bridge.Chain.Marks (lag measurable_lag)
open NearLeg (width)
open Qualification (amplitude amplitude_pos)
open Height.Wave (Space)
open Long.Cone.State (Window place)
open Arrival
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p ρ K K₁ F C C₁ : ℝ}
  {M m n k l : ℕ} {S : Arrival} {κ f φ : Space → ℝ}

def Grain (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : ℝ) (m : ℕ) (C : ℝ)
    (S : Arrival) (v : ℕ) : Prop :=
  ∀ {o : Site} {l : ℕ}, block o l ⊆ frame S.o v → ∀ a, ∀ b ∈ S.panel v,
    Marked.total S.graph S.q a b (fun r =>
      ENNReal.ofReal (Marked.stay ((block o l).image S.P) r ^ m)) ≤
        ENNReal.ofReal (C * Relative.scale ν p m l *
          ∑ x ∈ (block o l).image S.P, response S.graph S.q a x)

theorem exists_grain (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) :
    ∃ (m : ℕ) (C : ℝ) (r : ℕ → ℝ), 2 ≤ m ∧ 3 < (3-p)*m ∧ 0 < C ∧
      (∀ v, 0 < r v) ∧ ∀ (S : Arrival) (v : ℕ), S.Ready 16 v →
        Retain.Weak.Interior ν (Relative.Weak.State.ofGraph S.graph S.q S.P)
          (frame S.o v) (r v) → Grain ν p m C S v := by
  obtain ⟨m,C,hm,hg,hC,h⟩ := Retain.Weak.grain hν hp hp'
  refine ⟨m,C,fun v => (h (5+v)).choose,hm,hg,hC,
    fun v => (h (5+v)).choose_spec.1,?_⟩
  intro S v hs hpr o l hb a b hbp
  have hr (z : Site) (hz : z ∈ frame S.o v) := hs.right z (panel_subset le_rfl hz)
  have hc (z : Site) (hz : z ∈ frame S.o v) := hs.clock z (panel_subset le_rfl hz)
  obtain ⟨f,w,_,he,hflow⟩ := Mark.flow S.graph hs.nonneg hs.upper S.loc S.P
    (frame S.o v) hr hc a
  let _ : ∀ t, IsFiniteMeasure (family S.graph S.q a f t) :=
    fun _ => Marked.law_finite _ _ _ hs.nonneg
  have hbt := mem_panel.mp hbp
  have hfb : f (S.loc b) = b := (he _ hbt).trans (hs.left b (panel_subset le_rfl hbt))
  have hi : Set.InjOn S.P (block o l) := fun x hx y hy hxy =>
    (hr x (hb hx)).symm.trans ((congrArg S.loc hxy).trans (hr y (hb hy)))
  have hf (x : Site) (hx : x ∈ block o l) := he x (hb hx)
  have hcell := (h (5+v)).choose_spec.2 (o := Relative.Probe.base S.o v) le_rfl
    hflow (Mark.interior_approx S.graph he hpr) hb (S.loc b) hbt
  rw [Margin.total_power S.graph hs.nonneg hs.upper hf hi,
    ← Mark.mass_image S.graph hs.nonneg a hf hi]
  refine ENNReal.ofReal_le_ofReal ?_
  have hμ : family S.graph S.q a f (S.loc b) = Marked.law S.graph S.q a b := by
    rw [family,hfb]
  rw [hμ] at hcell
  exact hcell

theorem cell_power (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) (hρ : ρ < 16) (hS : S.Ready M n) (hC : 0 < C) (hK : 0 ≤ K)
    (hK₁ : 0 ≤ K₁) (hF : 0 ≤ F)
    (hw : width ν p n ≤ C₁*amplitude ν (2^n)) (hkl : l+k = n) {o' : Site}
    (hg : ∀ a, ∀ b ∈ S.panel n, Marked.total S.graph S.q a b (fun r => ENNReal.ofReal (Marked.stay ((block o' l).image S.P) r^m)) ≤
      ENNReal.ofReal (C*Relative.scale ν p m l*∑ x ∈ (block o' l).image S.P, response S.graph S.q a x))
    (hκ : Window κ ρ) (hf : Window f ρ) (hfF : ∀ x, f x ≤ F) (hφK : ∀ x, φ x ≤ K)
    (hφ : ∀ x : S.I, φ (place n S.o (S.loc x)) ≠ 0 → x ∈ (block o' l).image S.P)
    (hone : ∀ y ∈ (block o' l).image S.P, (medium hν n S hS.nonneg).one κ S.q y ≤ K₁) :
    final S.graph ((medium hν n S hS.nonneg).spot κ) [] ((medium hν n S hS.nonneg).raw f)
      (fun r => lag ((medium hν n S hS.nonneg).mark φ) S.q r^m) S.q ≤
        ENNReal.ofReal (32^3*F*(C*K₁)*(K*C₁)^m*(((2:ℝ)^k)^(-(3-p)))^m) := by
  let N := medium hν n S hS.nonneg
  let D' := (block o' l).image S.P
  let U := ((2:ℝ)^n)^3*amplitude ν (2^n)
  have hq := hS.nonneg
  have hQ := hS.upper
  have hb := amplitude_pos hν (2^n)
  have hA := Threshold.axial_pos hν (2^n)
  have hv : (0:ℝ) < ((2:ℝ)^n)^3 := by positivity
  have hU : 0 < U := by positivity
  have hsc := (scale_pos hν p m l).le
  have hd₀ := (duration_pos hν p l).le
  let R (a : S.I) : ℝ := ∑ x ∈ D', response S.graph S.q a x
  have hR (a : S.I) : 0 ≤ R a := Finset.sum_nonneg fun x _ => response_nonneg ..
  let P := (K/U)^m*(C*Relative.scale ν p m l)
  have hP : 0 ≤ P := by positivity
  have hmeas : Measurable fun r : S.I → ℝ => lag (N.mark φ) S.q r^m := (measurable_lag _ _).pow_const m
  -- the time in the cell is at most the number of its sites times the unit
  have hlag (r : S.I → ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ S.q) : lag (N.mark φ) S.q r^m ≤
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
        have : φ (place n S.o (S.loc x)) = 0 := by
          by_contra h
          exact hx (hφ x h)
        change ENNReal.ofReal (φ (place n S.o (S.loc x))/U)*_ = 0
        rw [this,zero_div,ENNReal.ofReal_zero,zero_mul]
    refine (pow_le_pow_left' h₂ m).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity),mul_pow,ENNReal.ofReal_mul (by positivity)]
  have hterm (a b : S.I) : N.raw f b*∫⁻ t, lag (N.mark φ) S.q (t 0)^m ∂Marked.law S.graph S.q a b ≤
      N.raw f b*(ENNReal.ofReal P*ENNReal.ofReal (R a)) := by
    by_cases hfb : f (place n S.o (S.loc b)) = 0
    · change ENNReal.ofReal (f (place n S.o (S.loc b)))*_ ≤ ENNReal.ofReal (f (place n S.o (S.loc b)))*_
      rw [hfb,ENNReal.ofReal_zero,zero_mul,zero_mul]
    have hbD : b ∈ S.panel n := place_panel hρ (by
      by_contra hn
      exact hfb (hf.outside _ (not_le.mp hn)))
    refine mul_le_mul_right ?_ _
    have hms : Measurable fun r : S.I → ℝ => ENNReal.ofReal (Marked.stay D' r^m) := by unfold Marked.stay; fun_prop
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
    have hc := count_box hν hS hM hρ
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
    have e (a : S.I) : N.spot κ a*ENNReal.ofReal (R a) =
        ENNReal.ofReal (κ (place n S.o (S.loc a))/((((2:ℝ)^n)^3)^2*axial ν (2^n))*R a) :=
      (ENNReal.ofReal_mul (div_nonneg (hκ.nonneg _) (by positivity))).symm
    have hsum : ∑ a, N.spot κ a*ENNReal.ofReal (R a) =
        ENNReal.ofReal (∑ a : S.I, κ (place n S.o (S.loc a))/((((2:ℝ)^n)^3)^2*axial ν (2^n))*R a) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (div_nonneg (hκ.nonneg _) (by positivity)) (hR a)]
      exact Finset.sum_congr rfl fun a _ => e a
    rw [hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : ∑ a : S.I, κ (place n S.o (S.loc a))/((((2:ℝ)^n)^3)^2*axial ν (2^n))*R a = (∑ x ∈ D', N.one κ S.q x)/((2:ℝ)^n)^3 := by
      simp only [R,Finset.mul_sum]
      rw [Finset.sum_comm,Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      change _ = (∑ a : S.I, κ (place n S.o (S.loc a))*response S.graph S.q a x)/(((2:ℝ)^n)^3*axial ν (2^n))/((2:ℝ)^n)^3
      rw [Finset.sum_div,Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp
    rw [h₁]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_sum hone).trans ?_) hv.le
    rw [Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK₁
    rw [← block_card o' l]
    exact Nat.cast_le.mpr Finset.card_image_le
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

end

/-! The high moment in each charted cell controls the contribution
of neighbouring marks. The count grows as the inverse cell volume. -/
section

open MeasureTheory Filter Set QFTInfra.Foundation NonGaussian Threshold Relative Bridge
open Long.Cone Long.Cone.Order Bridge.Chain
open Long.Cone.Local hiding sparse_state close_cells cell_power state_grain
open Relative.Probe (frame)
open Bridge.Chain.Marks (lag measurable_lag)
open Bridge.Chain.Local (nears)
open NearLeg (width)
open Harmonic (Limit.Joint)
open Qualification (amplitude amplitude_pos)
open Height.Wave (Space)
open Long.Cone.State (Window place)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η p ρ ρ₁ C C₁ : ℝ}
  {M m L : ℕ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ}
  {S : ℕ → Arrival} {κ f φ : Space → ℝ}

theorem close_cells (hj : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hS : ∀ i, (S i).Ready M (v i)) (hbound : ∀ i, (S i).Bounds ν (v i))
    (hm : 2 ≤ m) (hg : 3 < (3-p)*m) (hC : 0 < C) (hgrain : ∀ i, Grain ν p m C (S i) (v i)) (hC₁ : 0 ≤ C₁)
    (hw : ∀ᶠ i in (𝒰:Filter ℕ), width ν p (v i) ≤ C₁*amplitude ν (2^(v i))) (hκ : Window κ ρ) (hf : Window f ρ) (hφ : Window φ ρ₁)
    (hρ : ρ₁ < ρ) (hρ' : ρ < 16) (hL : ρ₁ ≤ L)
    (hσ : Start 𝒰 (Arrival.media hj.free v S fun i => (hS i).nonneg) ρ fun i => (Arrival.media hj.free v S (fun i => (hS i).nonneg) i).spot κ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ᶠ i in (𝒰:Filter ℕ), ∑ z ∈ nears L j,
      (Arrival.media hj.free v S (fun i => (hS i).nonneg) i).read ((Arrival.media hj.free v S (fun i => (hS i).nonneg) i).spot κ)
        [cell j φ z.1,cell j φ z.2] f ≤ ε := by
  have hν := hj.free
  let N := Arrival.media hν v S fun i => (hS i).nonneg
  obtain ⟨K,hK,hφK⟩ := Order.Window.bounded hφ
  obtain ⟨F,hF,hfF⟩ := Order.Window.bounded hf
  have hφ' : Window φ ρ := Order.Window.mono hφ hρ.le
  -- the local legs are bounded
  have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left h𝒰
  let D := |Harmonic.Volume.mass ν atTop v 1|+1
  obtain ⟨K₂,hK₂⟩ := Retain.Calm.state_upper hν hp hp' hM hρ' hC₁ hκ hκ D
  let K₁ := max K₂ 0
  -- the moments of the full time
  obtain ⟨T₀,t₀,h₀⟩ := hσ.total (l := []) (fun _ h => absurd h List.not_mem_nil) hf
  obtain ⟨T₂,t₂,h₂⟩ := hσ.total (l := [φ,φ]) (fun ψ h => by simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; rwa [h]) hf
  obtain ⟨T₆,t₆,h₆⟩ := hσ.total (l := [φ,φ,φ,φ,φ,φ]) (fun ψ h => by simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; rwa [h]) hf
  obtain ⟨e,he,hee⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e+ENNReal.ofReal e+ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | ht
    · exact ⟨1,one_pos,le_top⟩
    · have h := ENNReal.toReal_pos hε ht
      refine ⟨ε.toReal/3,by positivity,?_⟩
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))).trans (ENNReal.ofReal_toReal ht).le
  let B := (T₀+T₂+T₆).toReal+1
  have hB : 0 < B := by positivity
  have hTB : T₀+T₂+T₆ ≤ ENNReal.ofReal B := by
    refine (ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨t₀,t₂⟩,t₆⟩)).ge.trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_add_of_nonneg_right zero_le_one
  let θ := e/(343*B)
  have hθ : 0 < θ := by positivity
  have hθB : ENNReal.ofReal (343*θ)*ENNReal.ofReal B = ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [θ]
    field_simp
  let A := 343/(4*θ*θ^m)
  have hA : 0 < A := by positivity
  let B₀ := 32^3*F*(C*K₁)*(K*C₁)^m
  have hB₀ : 0 ≤ B₀ := by positivity
  let y := 3-(3-p)*m
  let ϑ := (2:ℝ)^y
  have hϑ₀ : 0 ≤ ϑ := by positivity
  have hϑ : ϑ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simp only [y]; linarith only [hg])
  obtain ⟨k₀,hk₀⟩ := (Metric.tendsto_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hϑ₀ hϑ).const_mul ((4*(L:ℝ)+1)^3*B₀))) (e/A) (by positivity)
  obtain ⟨k₁,hk₁⟩ : ∃ k₁ : ℕ, ∀ k ≥ k₁, 4/(2:ℝ)^(k+1) ≤ ρ-ρ₁ := by
    obtain ⟨k₁,hk⟩ := exists_nat_gt (4/(ρ-ρ₁))
    have hd : 0 < ρ-ρ₁ := sub_pos.mpr hρ
    refine ⟨k₁,fun k hkk => ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd] at hk
    have h₁ : (k₁:ℝ) ≤ 2^(k+1) := by
      have : k₁ < 2^(k+1) := (hkk.trans (Nat.le_succ k)).trans_lt Nat.lt_two_pow_self
      exact_mod_cast this.le
    have := mul_le_mul_of_nonneg_right h₁ hd.le
    linarith only [hk,this]
  refine ⟨max k₀ k₁+1,fun j hjj => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  have hk := hk₀ k (by omega)
  rw [mul_zero,Real.dist_eq,sub_zero] at hk
  have hkk := hk₁ k (by omega)
  filter_upwards [hw,hmass.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))),h₀,h₂,h₆,
    h𝒰 (hj.grows.eventually (eventually_ge_atTop (k+1)))] with i i₁ i₂ i₃ i₄ i₅ i₆
  have hbox : boxSum ν (2^(v i)) ≤ D*(((2:ℝ)^(v i))^3*axial ν (2^(v i))) :=
    ((div_lt_iff₀ (mul_pos (by positivity) (Harmonic.Pair.positive hν .magnetic _))).mp i₂).le
  obtain ⟨g,hgv⟩ : ∃ g, v i = g+(k+1) := ⟨v i-(k+1),by omega⟩
  have hst := hS i
  have cellbound (z : Site) : final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun r => lag ((N i).mark (cell (k+1) φ z)) (N i).q r^m) (N i).q ≤
      ENNReal.ofReal (B₀*(((2:ℝ)^k)^(-(3-p)))^m) := by
    by_cases hz : ∀ x, cell (k+1) φ z x = 0
    · have hz' : cell (k+1) φ z = fun _ => 0 := funext hz
      have hl (r : (N i).I → ℝ) : lag ((N i).mark (cell (k+1) φ z)) (N i).q r^m = 0 := by
        rw [hz',mark_zero]
        simp only [lag,zero_mul,Finset.sum_const_zero]
        exact zero_pow (by omega)
      simp only [hl]
      have h := final_scale (N i).graph (σ := (N i).spot κ) (l := []) (τ := (N i).raw f) (q := (N i).q) (X := fun _ => 0) measurable_const 0
      simp only [zero_mul] at h
      rw [h]
      exact zero_le
    obtain ⟨x₀,hx₀⟩ := not_forall.mp hz
    have near (x : Site) (hx : x ∈ block (corner (S i).o z g) (g+1)) : ‖place (v i) (S i).o x‖ ≤ ρ := by
      rw [hgv]
      exact corner_near hφ hx₀ hkk hx
    have hfr : block (corner (S i).o z g) (g+1) ⊆ frame (S i).o (v i) := fun x hx => near_frame hρ' (near x hx)
    refine cell_power (l := g+1) (k := k) (o' := corner (S i).o z g) hν hM hρ' hst hC hK.le (le_max_right _ _) hF.le i₁ (by omega)
      (hgrain i hfr) hκ hf hfF
      (fun x => (cell_le hφ.nonneg _ _ x).trans (hφK x)) (fun x hx => ?_) fun y hy => ?_
    · rw [hgv] at hx
      have hx' : (S i).loc x ∈ block (corner (S i).o z g) (g+1) := cell_inside hx
      exact Finset.mem_image.mpr ⟨_,hx',hst.left x (Arrival.panel_subset hM (hfr hx'))⟩
    · obtain ⟨y,hsite,rfl⟩ := Finset.mem_image.mp hy
      have hy' : (S i).P y ∈ (N i).within ρ := by
        refine (N i).mem_within.mpr ?_
        change ‖place (v i) (S i).o ((S i).loc ((S i).P y))‖ ≤ ρ
        rw [hst.right _ (Arrival.panel_subset hM (hfr hsite))]
        exact near _ hsite
      have h₁ := hK₂ (S i) (v i) hst (hbound i) i₁ hbox _ hy'
      have h₂ := (N i).two_nonneg hst.nonneg hκ.nonneg hκ.nonneg ((S i).P y)
      exact (by linarith only [h₁,h₂] : _ ≤ K₂).trans (le_max_left _ _)
  have hsum : ∑ z ∈ box (L*2^(k+1)), final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun r => lag ((N i).mark (cell (k+1) φ z)) (N i).q r^m) (N i).q ≤
      ENNReal.ofReal (e/A) := by
    refine (Finset.sum_le_sum fun z _ => cellbound z).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((le_abs_self _).trans hk.le))
    have hcount : ((box (L*2^(k+1))).card:ℝ) ≤ (4*(L:ℝ)+1)^3*((2:ℝ)^k)^3 := by
      rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
      push_cast
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      have : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith only [this]
    have hr : ((2:ℝ)^k)^3*(((2:ℝ)^k)^(-(3-p)))^m = ϑ^k := by
      have hb : (0:ℝ) ≤ 2 := by norm_num
      rw [← Real.rpow_natCast (2:ℝ) k,← Real.rpow_mul hb,← Real.rpow_natCast _ 3,← Real.rpow_mul hb,
        ← Real.rpow_natCast _ m,← Real.rpow_mul hb,← Real.rpow_add (by norm_num),← Real.rpow_natCast _ k,
        ← Real.rpow_mul hb]
      congr 1
      push_cast
      ring
    refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq ?_
    rw [← hr]
    ring
  have n₀ : final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun _ => 1) (N i).q ≤ T₀ := by
    refine le_trans (le_of_eq ?_) i₃
    congr 1
  have n₂ : final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun r => lag ((N i).mark φ) (N i).q r^2) (N i).q ≤ T₂ := by
    refine le_trans (le_of_eq ?_) i₄
    congr 1
    funext r
    simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  have n₆ : final (N i).graph ((N i).spot κ) [] ((N i).raw f) (fun r => lag ((N i).mark φ) (N i).q r^6) (N i).q ≤ T₆ := by
    refine le_trans (le_of_eq ?_) i₅
    congr 1
    funext r
    simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  refine (near_load (N i) ((N i).spot κ) f hφ hL (k+1) m hθ hθ).trans (le_trans ?_ hee)
  have b₁ : T₀+T₂ ≤ T₀+T₂+T₆ := le_self_add
  have b₂ : T₀+T₆ ≤ T₀+T₂+T₆ := add_le_add_left le_self_add _
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (mul_le_mul_right ((add_le_add n₀ n₂).trans (b₁.trans hTB)) _).trans_eq hθB
  · exact (mul_le_mul_right ((add_le_add n₀ n₆).trans (b₂.trans hTB)) _).trans_eq hθB
  · refine (mul_le_mul_right hsum _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hA.le]
    congr 1
    field_simp

theorem sparse_state (hj : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hS : ∀ i, (S i).Ready M (v i)) (hB : ∀ i, (S i).Bounds ν (v i))
    (hm : 2 ≤ m) (hg : 3 < (3-p)*m) (hC : 0 < C) (hgrain : ∀ i, Grain ν p m C (S i) (v i)) (hC₁ : 0 ≤ C₁)
    (hw : ∀ᶠ i in (𝒰:Filter ℕ), width ν p (v i) ≤ C₁*amplitude ν (2^(v i))) (hρ : ρ₁ < ρ) (hρ' : ρ < 16)
    (SM : ∀ κ, Window κ ρ → Start 𝒰 (Arrival.media hj.free v S fun i => (hS i).nonneg) ρ
      fun i => (Arrival.media hj.free v S (fun i => (hS i).nonneg) i).spot κ) :
    Sparse 𝒰 (Arrival.media hj.free v S fun i => (hS i).nonneg) ρ₁ ρ := fun κ _ _ hκ hf hφ _ hL _ hε =>
  close_cells hj hη h𝒰 hp hp' hM hS hB hm hg hC hgrain hC₁ hw hκ hf hφ hρ hρ' (hρ.le.trans hL) (SM κ hκ) hε

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
