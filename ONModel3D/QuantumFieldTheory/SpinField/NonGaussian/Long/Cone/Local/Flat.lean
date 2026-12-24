module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Box
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Middle

/-! The local legs and marks of arrival states approach the potential on every ball which is covered by the panel. First the radii are full, and the loss to the given radii is paid by the damage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge (response pairResponse freeGraph pairResponse_nonneg)
open Bridge.Prediction (region mem_region)
open Bridge.Chain.Lattice (Bump smear crossLabel vertex armLabel)
open Bridge.Chain.Local (World Forked magnet uniform_cross uniform_leg)
open Harmonic (Limit.Joint)
open Harmonic.Spatial (point index)
open Height.Wave (Space)
open State Full
open Qualification (amplitude amplitude_pos)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α r M ε R ρ p C K : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {n L : ℕ}
  {f h φ : Space → ℝ} {S : ℕ → Arrival}


/-- The same arrival state with full radii. -/
def full (S : Arrival) : Arrival := ⟨S.box,S.o,S.a,1⟩

theorem box_region (hL : L ≤ n) {o x : Site} (h : x-o ∈ box (L*2^n)) : x ∈ region o (n*2^n) := by
  refine mem_region.mpr (Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp h).trans ?_))
  exact_mod_cast Nat.mul_le_mul_right _ hL

theorem region_sub {Λ : Finset Site} {o : Site} (hw : Faithful ν n o Λ) (hL : L ≤ n) : region o (L*2^n) ⊆ Λ := fun _ hx =>
  hw.1 (box_region hL (mem_region.mp hx))

/-- The sum over a window of a function close to a kernel on the box. -/
theorem window_close {Λ : Finset Site} {o : Site} (hw : Faithful ν n o Λ) (hf : Window f r) (hr : r ≤ L) (hL : L ≤ n)
    {T : ↥Λ → ℝ} {J : Site → ℝ} {e : ℝ} (h : ∀ x : ↥Λ, x.val ∈ region o (n*2^n) → |T x-J (x.val-o)| ≤ e) :
    |∑ x : ↥Λ, f (place n o x.val)*T x-∑ x ∈ box (L*2^n), f (place n 0 x)*J x| ≤ e*∑ x ∈ box (L*2^n), f (place n 0 x) := by
  have h₁ := window_sum hf hr (region_sub hw hL) J
  have h₂ := window_sum hf hr (region_sub hw hL) fun _ => 1
  simp only [mul_one] at h₂
  rw [← h₁,← h₂,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hf.nonneg _),mul_comm]
  by_cases hx : x.val-o ∈ box (L*2^n)
  · exact mul_le_mul_of_nonneg_right (h x (box_region hL hx)) (hf.nonneg _)
  · rw [place_shift,box_zero hf hr hx,mul_zero,mul_zero]

theorem place_site (hr : r ≤ L) {o x : Site} (h : ‖place n o x‖ ≤ r) : x-o ∈ box (L*2^n) := by
  rw [place_shift,place_point] at h
  have h₁ := (flat_le (WithLp.toLp 2 (point n (x-o)))).trans (h.trans hr)
  rw [WithLp.ofLp_toLp,Harmonic.Volume.snap_norm,div_le_iff₀ (by positivity)] at h₁
  refine Critical.mem_box_norm.mpr ?_
  push_cast
  exact h₁

/-- The leg of an arrival state with full radii and the word of the free state. -/
theorem one_close (hν : IsFreeBoundaryState betaChi ν) {S : Arrival} (hw : S.Wide (Faithful ν) n) (hq : 0 ≤ (full S).q)
    (hf : Window f r) (hr : r ≤ L) (hL : L ≤ n) (hA : Bump (flatten f) M L) {y : ↥S.box} (hy : ‖place n S.o y.val‖ ≤ r) :
    |(medium hν n (full S) hq).one f 1 y-smear ν n (fun _ : Unit => flatten f) armLabel fun _ => y.val-S.o| ≤
      ((n:ℝ)+1)⁻¹*((∑ x ∈ box (L*2^n), f (place n 0 x))/((2:ℝ)^n)^3) := by
  have hA' := Threshold.axial_pos hν (2^n)
  have hv : (0:ℝ) < ((2:ℝ)^n)^3 := by positivity
  have hy' := box_region hL (place_site hr hy)
  have h := window_close (T := fun x => response (freeGraph betaChi_pos.le S.box) 1 x y)
    (J := fun x => twoPoint ν (x-(y.val-S.o))) hw hf hr hL fun x hx => by
      have := faithful_leg hν hw hx hy'
      rwa [sub_sub_sub_cancel_right]
  rw [leg_sum hν hA]
  have e₁ : (medium hν n (full S) hq).one f 1 y = (∑ x : ↥S.box, f (place n S.o x.val)*
      response (freeGraph betaChi_pos.le S.box) 1 x y)/(((2:ℝ)^n)^3*axial ν (2^n)) := rfl
  have e₂ : (∑ x ∈ box (L*2^n), flatten f (point n x)*twoPoint ν (x-(y.val-S.o))) =
      ∑ x ∈ box (L*2^n), f (place n 0 x)*twoPoint ν (x-(y.val-S.o)) :=
    Finset.sum_congr rfl fun x _ => by rw [place_point]; rfl
  rw [e₁,e₂,← div_eq_inv_mul,← sub_div,abs_div,abs_of_pos (mul_pos hv hA'),div_le_iff₀ (mul_pos hv hA')]
  refine h.trans_eq ?_
  field_simp

/-- The mark of an arrival state with full radii and the word of the free state. -/
theorem two_close (hν : IsFreeBoundaryState betaChi ν) {S : Arrival} (hw : S.Wide (Faithful ν) n) (hq : 0 ≤ (full S).q)
    (hf : Window f r) (hh : Window h r) (hr : r ≤ L) (hL : L ≤ n) (hA : Bump (flatten f) M L) (hB : Bump (flatten h) M L)
    {y : ↥S.box} (hy : ‖place n S.o y.val‖ ≤ r) :
    |(medium hν n (full S) hq).two f h 1 y-smear ν n ![flatten f,flatten h] crossLabel (fun _ => y.val-S.o)/2| ≤
      ((n:ℝ)+1)⁻¹*((∑ x ∈ box (L*2^n), f (place n 0 x))/((2:ℝ)^n)^3*((∑ x ∈ box (L*2^n), h (place n 0 x))/((2:ℝ)^n)^3)) := by
  have hA' := Threshold.axial_pos hν (2^n)
  have hB' := amplitude_pos hν (2^n)
  have hv : (0:ℝ) < ((2:ℝ)^n)^3 := by positivity
  have hy' := box_region hL (place_site hr hy)
  let z := y.val-S.o
  let e := axial ν (2^n)*amplitude ν (2^n)/((n:ℝ)+1)
  let T (x w : ↥S.box) := pairResponse (freeGraph betaChi_pos.le S.box) 1 x w y
  -- first the second leg, then the first one
  have h₁ (x : ↥S.box) (hx : x.val ∈ region S.o (n*2^n)) := window_close (T := T x) (e := e)
    (J := fun w => vertex ν (x.val-S.o) w z) hw hh hr hL fun w hw' => by
      have := faithful_cross hν hw hx hw' hy'
      have hs := vertex_shift hν S.o (x.val-S.o) (w.val-S.o) z
      rw [add_sub_cancel,add_sub_cancel,add_sub_cancel] at hs
      rw [← hs]
      exact this
  have h₂ := window_close (T := fun x => ∑ w : ↥S.box, h (place n S.o w.val)*T x w)
    (J := fun x => ∑ w ∈ box (L*2^n), h (place n 0 w)*vertex ν x w z) hw hf hr hL h₁
  rw [cross_sum hν hA hB]
  have e₁ : (medium hν n (full S) hq).two f h 1 y = ((∑ x : ↥S.box, f (place n S.o x.val)*
      ∑ w : ↥S.box, h (place n S.o w.val)*T x w)/2)/((((2:ℝ)^n)^3)^2*axial ν (2^n)*amplitude ν (2^n)) := by
    change ((∑ x : ↥S.box, ∑ w : ↥S.box, f (place n S.o x.val)*h (place n S.o w.val)*T x w)/2)/_ = _
    simp only [Finset.mul_sum,mul_assoc]
  have e₂ : (∑ x ∈ box (L*2^n), ∑ w ∈ box (L*2^n), flatten f (point n x)*(flatten h (point n w)*vertex ν x w z)) =
      ∑ x ∈ box (L*2^n), f (place n 0 x)*∑ w ∈ box (L*2^n), h (place n 0 w)*vertex ν x w z := by
    simp only [Finset.mul_sum,flatten,← place_point]
  have hu : 0 < (((2:ℝ)^n)^3)^2*axial ν (2^n)*amplitude ν (2^n) := by positivity
  change |_-((((2:ℝ)^n)^6*(axial ν (2^n)*amplitude ν (2^n)))⁻¹*_)/2| ≤ _
  rw [e₁,e₂]
  set X := ∑ x : ↥S.box, f (place n S.o x.val)*∑ w : ↥S.box, h (place n S.o w.val)*T x w
  set Y := ∑ x ∈ box (L*2^n), f (place n 0 x)*∑ w ∈ box (L*2^n), h (place n 0 w)*vertex ν x w z
  set P := ∑ x ∈ box (L*2^n), f (place n 0 x)
  set Q := ∑ x ∈ box (L*2^n), h (place n 0 x)
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => hf.nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => hh.nonneg _
  have e₃ : X/2/((((2:ℝ)^n)^3)^2*axial ν (2^n)*amplitude ν (2^n))-(((2:ℝ)^n)^6*(axial ν (2^n)*amplitude ν (2^n)))⁻¹*Y/2 =
      (X-Y)/2/((((2:ℝ)^n)^3)^2*axial ν (2^n)*amplitude ν (2^n)) := by
    field_simp
  rw [e₃,abs_div,abs_div,abs_of_pos hu,abs_of_pos (two_pos (α := ℝ)),div_le_iff₀ hu]
  have h₃ : |X-Y|/2 ≤ e*Q*P := by
    have : 0 ≤ e*Q*P := by positivity
    linarith only [h₂,abs_nonneg (X-Y),this]
  refine h₃.trans_eq ?_
  simp only [e]
  field_simp

/-- The potential of a window in the coordinates of the lattice points. -/
theorem pot_clean (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (f : Space → ℝ) (x : Space) :
    Order.pot (clean (green ν v)) f x = magnet ν 𝒰 v (flatten f) x.ofLp := by
  have h := pot_magnet hj hη hη' h𝒰 1 f x
  rw [one_mul] at h
  rw [← h]
  refine integral_congr_ae ?_
  have hx : ∀ᵐ y : Space, y ≠ x := measure_eq_zero_iff_ae_notMem.mp (measure_singleton x)
  filter_upwards [hx] with y hy
  rw [clean_eq (sub_ne_zero.mpr hy.symm)]
  change _ = 1*green ν v (x-y).ofLp*f y
  rw [one_mul]

theorem full_nonneg (S : Arrival) : 0 ≤ (full S).q := fun _ => zero_le_one

/-- With full radii the local readings are uniformly close to the potential. -/
theorem slip_full (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop)
    (W : World ν η 𝒰 v) (hT : Forked ν 𝒰 v α) (hw : ∀ i, (S i).Wide (Faithful ν) (v i)) (hf : Window f ρ) (hh : Window h ρ)
    (hε : 0 < ε) : ∀ᶠ i in (𝒰:Filter ℕ), ∀ y : ↥(S i).box, ‖place (v i) (S i).o y.val‖ ≤ ρ →
      (medium hj.free (v i) (full (S i)) (full_nonneg _)).slip (clean (green ν v)) α f h 1 y ≤ ε := by
  have hν := hj.free
  obtain ⟨L,hL⟩ := exists_nat_ge ρ
  obtain ⟨C₁,hC₁,h₁⟩ := flatten_bump hf hL
  obtain ⟨C₂,hC₂,h₂⟩ := flatten_bump hh hL
  have hA := h₁ _ (le_max_left C₁ C₂)
  have hB := h₂ _ (le_max_right C₁ C₂)
  have ha := flatten_continuous hf
  have hb := flatten_continuous hh
  have t₁ := (window_volume hj.grows hf hL).mono_left h𝒰
  have t₂ := (window_volume hj.grows hh hL).mono_left h𝒰
  have t₀ : Tendsto (fun i => ((v i:ℝ)+1)⁻¹) (𝒰:Filter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp (hj.grows.mono_left h𝒰)))
  have t₃ := t₀.mul t₁
  have t₄ := t₀.mul (t₁.mul t₂)
  rw [zero_mul] at t₃ t₄
  have hε' : 0 < ε/4 := by positivity
  filter_upwards [t₃.eventually (gt_mem_nhds hε'),t₄.eventually (gt_mem_nhds hε'),uniform_leg W ha hA L hε',
    uniform_cross W hT ha hb hA hB L hε',h𝒰 (hj.grows.eventually (eventually_ge_atTop L))] with i i₁ i₂ i₃ i₄ i₅ y hy
  have c₁ := one_close hν (hw i) (full_nonneg _) hf hL i₅ hA hy
  have c₂ := two_close hν (hw i) (full_nonneg _) hf hh hL i₅ hA hB hy
  have hp : place (v i) (S i).o y.val = WithLp.toLp 2 (point (v i) (y.val-(S i).o)) := by rw [place_shift,place_point]
  have hn : ‖point (v i) (y.val-(S i).o)‖ ≤ L := by
    rw [hp] at hy
    exact (flat_le (WithLp.toLp 2 (point (v i) (y.val-(S i).o)))).trans (hy.trans hL)
  have c₃ := i₃ _ hn
  have c₄ := i₄ _ hn
  have e₁ : Order.pot (clean (green ν v)) f (place (v i) (S i).o y.val) = magnet ν 𝒰 v (flatten f) (point (v i) (y.val-(S i).o)) := by
    rw [pot_clean hj hη hη' h𝒰,hp]
  have e₂ : Order.pot (clean (green ν v)) h (place (v i) (S i).o y.val) = magnet ν 𝒰 v (flatten h) (point (v i) (y.val-(S i).o)) := by
    rw [pot_clean hj hη hη' h𝒰,hp]
  change |_-Order.pot (clean (green ν v)) f (place (v i) (S i).o y.val)|+
    |_-α*Order.pot (clean (green ν v)) f (place (v i) (S i).o y.val)*Order.pot (clean (green ν v)) h (place (v i) (S i).o y.val)| ≤ ε
  rw [e₁,e₂]
  have d₁ := abs_le.mp (c₁.trans i₁.le)
  have d₂ := abs_le.mp (c₂.trans i₂.le)
  have d₃ := abs_le.mp c₃
  have d₄ := abs_le.mp c₄
  have q₁ : |(medium hν (v i) (full (S i)) (full_nonneg _)).one f 1 y-magnet ν 𝒰 v (flatten f) (point (v i) (y.val-(S i).o))| ≤ ε/2 :=
    abs_le.mpr ⟨by linarith only [d₁.1,d₃.1],by linarith only [d₁.2,d₃.2]⟩
  have q₂ : |(medium hν (v i) (full (S i)) (full_nonneg _)).two f h 1 y-α*magnet ν 𝒰 v (flatten f) (point (v i) (y.val-(S i).o))*
      magnet ν 𝒰 v (flatten h) (point (v i) (y.val-(S i).o))| ≤ ε/2 :=
    abs_le.mpr ⟨by linarith only [d₂.1,d₄.1,hε],by linarith only [d₂.2,d₄.2,hε]⟩
  exact (add_le_add q₁ q₂).trans_eq (add_halves ε)

theorem riemann_box (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hw : ∀ i, (S i).Wide (Faithful ν) (v i))
    (hf : Window f r) : Tendsto (fun i => (∑ y : ↥(S i).box, f (place (v i) (S i).o y.val))/((2:ℝ)^(v i))^3) 𝒰 (𝓝 (∫ x, f x)) := by
  obtain ⟨L,hL⟩ := exists_nat_ge r
  refine ((window_volume hj.grows hf hL).mono_left h𝒰).congr' ?_
  filter_upwards [h𝒰 (hj.grows.eventually (eventually_ge_atTop L))] with i hi
  have h := window_sum hf hL (region_sub (hw i) hi) fun _ => 1
  simp only [mul_one] at h
  rw [h]

theorem count_box (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hw : ∀ i, (S i).Wide (Faithful ν) (v i))
    (hq : ∀ i, 0 ≤ (S i).q) (ρ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in (𝒰:Filter ℕ),
      (((media hj.free v S hq i).within ρ).card:ℝ) ≤ C*(media hj.free v S hq i).volume := by
  have hc := cut_window (show |ρ| < |ρ|+1 by linarith only)
  have hr := riemann_box hj h𝒰 hw hc
  refine ⟨|∫ x, cut |ρ| (|ρ|+1) x|+1,by positivity,?_⟩
  filter_upwards [hr.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))] with i hi
  have hv : (0:ℝ) < ((2:ℝ)^(v i))^3 := by positivity
  rw [div_lt_iff₀ hv] at hi
  refine le_trans ?_ hi.le
  rw [Finset.card_eq_sum_ones,Nat.cast_sum]
  refine (Finset.sum_le_sum fun y hy => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hc.nonneg _)
  have hy' := (Medium.mem_within _).mp hy
  rw [Nat.cast_one]
  exact (cut_one (show |ρ| < |ρ|+1 by linarith only) (hy'.trans (le_abs_self _))).ge

theorem drift_lost (N : Medium) {G : Space → ℝ} {r : N.I → ℝ} (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hr : 0 ≤ r) (hq : r ≤ N.q) :
    N.drift G α ρ f h r ≤ N.drift G α ρ f h N.q+N.lost ρ f h r := by
  rw [Medium.drift,Medium.drift,Medium.lost,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hv := N.volume_pos
  change _ ≤ _+ENNReal.ofReal (N.drop f h r y/N.volume)
  rw [← ENNReal.ofReal_add (div_nonneg (N.slip_nonneg _ _ _ _) hv.le) (div_nonneg (N.drop_nonneg hf hh hr hq y) hv.le),← add_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (N.slip_drop hf hh hr hq y) hv.le)

/-- A drift is small when all distances are small. -/
theorem drift_small (N : Medium) {G : Space → ℝ} {r : N.I → ℝ} (hC : 0 < C) (hε : 0 ≤ ε)
    (h₁ : ∀ y, ‖N.place y‖ ≤ ρ → N.slip G α f h r y ≤ ε/C) (h₂ : ((N.within ρ).card:ℝ) ≤ C*N.volume) :
    N.drift G α ρ f h r ≤ ENNReal.ofReal ε := by
  have hv := N.volume_pos
  refine (Finset.sum_le_sum fun y hy => ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (h₁ y (N.mem_within.mp hy)) hv.le)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
  field_simp

/-- The local legs and marks approach the potential when the loss of the radii vanishes. -/
theorem flat_of_lost (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop)
    (W : World ν η 𝒰 v) (hT : Forked ν 𝒰 v α) (hw : ∀ i, (S i).Wide (Faithful ν) (v i))
    (hq : ∀ i, 0 ≤ (S i).q) (hq' : ∀ i, (S i).q ≤ 1)
    (hl : ∀ f h, Window f ρ → Window h ρ → Tendsto (fun i => (medium hj.free (v i) (full (S i)) (full_nonneg _)).lost ρ f h (S i).q) 𝒰 (𝓝 0)) :
    Flat 𝒰 (media hj.free v S hq) (clean (green ν v)) α ρ := by
  obtain ⟨C,hC,hc⟩ := count_box hj h𝒰 hw hq ρ
  refine ⟨⟨C,hc⟩,fun w hw' => riemann_box hj h𝒰 hw hw',fun f h hf hh => ?_⟩
  have hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰:Filter ℕ), (media hj.free v S hq i).drift (clean (green ν v)) α ρ f h (S i).q ≤
      ENNReal.ofReal ε+(medium hj.free (v i) (full (S i)) (full_nonneg _)).lost ρ f h (S i).q := fun ε hε => by
    filter_upwards [slip_full hj hη hη' h𝒰 W hT hw hf hh (div_pos hε hC),hc] with i i₁ i₂
    let N := medium hj.free (v i) (full (S i)) (full_nonneg _)
    have h₁ : N.drift (clean (green ν v)) α ρ f h (S i).q ≤ _ := drift_lost N hf.nonneg hh.nonneg (hq i) (hq' i)
    exact h₁.trans (add_le_add_left (drift_small N hC hε.le i₁ i₂) _)
  refine ENNReal.tendsto_nhds_zero.mpr fun e he => ?_
  obtain ⟨δ,hδ,hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ+ENNReal.ofReal δ ≤ e := by
    rcases eq_or_ne e ⊤ with rfl | ht
    · exact ⟨1,one_pos,le_top⟩
    · have := ENNReal.toReal_pos he.ne' ht
      refine ⟨e.toReal/2,half_pos this,?_⟩
      rw [← ENNReal.ofReal_add (half_pos this).le (half_pos this).le,add_halves,ENNReal.ofReal_toReal ht]
  filter_upwards [hd δ hδ,ENNReal.tendsto_nhds_zero.mp (hl f h hf hh) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)] with i i₁ i₂
  exact i₁.trans ((add_le_add_right i₂ _).trans hδe)

theorem full_ready {M : ℕ} {S : Arrival} (hS : S.Ready M n) : (full S).Ready M n where
  intact := ⟨hS.intact.origin,hS.intact.inside,full_nonneg S,le_rfl,fun _ _ => rfl⟩
  outside := hS.outside
  row_pos := hS.row_pos.trans_le (Finset.sum_le_sum fun b _ => Bridge.response_mono _ hS.intact.upper S.a b)

/-- The local legs and marks of arrival states with vanishing relative damage approach the potential. -/
theorem flat_arrival {M : ℕ} (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop)
    (W : World ν η 𝒰 v) (hT : Forked ν 𝒰 v α) (hw : ∀ i, (S i).Wide (Faithful ν) (v i)) (hS : ∀ i, (S i).Ready M (v i))
    (hρ : ρ < 16) (hC : 0 ≤ C) (hwd : ∀ᶠ i in (𝒰:Filter ℕ), NearLeg.width ν p (v i) ≤ C*amplitude ν (2^(v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰:Filter ℕ), (S i).Small ν p (v i) ε) :
    Flat 𝒰 (media hj.free v S fun i => (hS i).intact.nonneg) (clean (green ν v)) α ρ := by
  have hν := hj.free
  refine flat_of_lost hj hη hη' h𝒰 W hT hw _ (fun i => (hS i).intact.upper) fun f h hf hh => ?_
  obtain ⟨A,hA,ha⟩ := lost_damage (p := p) hν hρ hC hf hh
  have hmass := (Harmonic.Volume.unit_mass hj hη.le).mono_left h𝒰
  let D := |Harmonic.Volume.mass ν atTop v 1|+1
  have hD : 0 < D := by positivity
  refine ENNReal.tendsto_nhds_zero.mpr fun e he' => ?_
  obtain ⟨δ,hδ,hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ e := by
    rcases eq_or_ne e ⊤ with rfl | ht
    · exact ⟨1,one_pos,le_top⟩
    · exact ⟨e.toReal,ENNReal.toReal_pos he'.ne' ht,(ENNReal.ofReal_toReal ht).le⟩
  let ε := δ/((A+1)*D)
  have hε : 0 < ε := by positivity
  filter_upwards [hwd,he ε hε,hmass.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))] with i h₁ h₂ h₃
  refine (ha (full (S i)) (v i) (full_ready (hS i)) h₁ (S i).q (hS i).intact.nonneg (hS i).intact.upper).trans (le_trans ?_ hδe)
  have hA' := Threshold.axial_pos hν (2^(v i))
  have hu : 0 < (((2:ℝ)^(v i))^3)^2*axial ν (2^(v i)) := by positivity
  have h₄ := Calm.state_harm hν (hS i) hε.le h₂
  change _*ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans ?_
  have h₅ : Margin.bulk ν (v i) ≤ D*((((2:ℝ)^(v i))^3)^2*axial ν (2^(v i))) := by
    have h₆ := ((div_lt_iff₀ (mul_pos (by positivity) hA')).mp h₃).le
    rw [Margin.bulk,Nat.cast_pow,Nat.cast_two]
    refine (mul_le_mul_of_nonneg_left h₆ (by positivity)).trans_eq ?_
    simp only [D]
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₅ hε.le) (by positivity)).trans ?_
  have h₇ : A/((((2:ℝ)^(v i))^3)^2*axial ν (2^(v i)))*(ε*(D*((((2:ℝ)^(v i))^3)^2*axial ν (2^(v i))))) = A/(A+1)*δ := by
    simp only [ε]
    field_simp
  rw [h₇]
  exact mul_le_of_le_one_left hδ.le ((div_le_one (by positivity)).mpr (by linarith only))

/-- With full radii the local legs and marks approach the potential on every ball. -/
theorem flat_full (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop)
    (W : World ν η 𝒰 v) (hT : Forked ν 𝒰 v α) (hw : ∀ i, (S i).Wide (Faithful ν) (v i)) (ρ : ℝ) :
    Flat 𝒰 (media hj.free v (fun i => full (S i)) fun i => full_nonneg (S i)) (clean (green ν v)) α ρ := by
  refine flat_of_lost (S := fun i => full (S i)) hj hη hη' h𝒰 W hT hw _ (fun i => le_rfl) fun f h _ _ => ?_
  refine tendsto_const_nhds.congr fun i => ?_
  let N := medium hj.free (v i) (full (S i)) (full_nonneg _)
  change (0:ℝ≥0∞) = N.lost ρ f h N.q
  rw [Medium.lost]
  refine (Finset.sum_eq_zero fun y _ => ?_).symm
  change ENNReal.ofReal (N.drop f h N.q y/N.volume) = 0
  rw [N.drop_self,zero_div,ENNReal.ofReal_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
