module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Chart

/-! The absolute error on the ordinary and marked responses may be
summed over all the legs in a window, with a fixed lattice box of
radius sixteen after rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

open MeasureTheory Filter QFTInfra.Foundation NonGaussian Bridge Threshold
open Long.Cone
open Long.Cone.State (Window place green flat_le)
open Long.Cone.Order (Medium clean)
open Long.Cone.Full (place_shift place_point vertex_shift window_volume)
open Long.Cone.Local (leg_sum cross_sum flatten flatten_bump flatten_continuous pot_clean)
open Bridge.Chain.Lattice (Bump smear crossLabel vertex armLabel)
open Bridge.Chain.Local (World Forked magnet uniform_cross uniform_leg)
open Harmonic (Limit.Joint)
open Harmonic.Spatial (point)
open Height.Wave (Space)
open Qualification (amplitude amplitude_pos)
open Arrival
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α r ε ρ K : ℝ} {v : ℕ → ℕ}
  {𝒰 : Ultrafilter ℕ} {n M : ℕ} {f h : Space → ℝ}

def full (S : Arrival) : Arrival := { S with q := 1 }

theorem full_nonneg (S : Arrival) : 0 ≤ (full S).q := fun _ => zero_le_one

theorem full_ready {S : Arrival} (hS : S.Ready M n) : (full S).Ready M n where
  nonneg := full_nonneg S
  upper := le_rfl
  left := hS.left
  right := hS.right
  clock := fun _ _ => rfl
  outside := hS.outside
  row_pos := hS.row_pos.trans_le (Finset.sum_le_sum fun b _ => response_mono _ hS.upper S.a b)

/-- The leg of an arrival state with full radii and the word of the free state. -/
theorem one_close (hν : IsFreeBoundaryState betaChi ν) {S : Arrival} (hs : S.Ready M n) (hM : 16 ≤ M) (hw : Legs ν n S)
    (hf : Window f r) (hr : r < 16) (hA : Bump (flatten f) K 16) {y : S.I} (hy : ‖place n S.o (S.loc y)‖ ≤ r) :
    |(medium hν n (full S) (full_nonneg S)).one f 1 y-smear ν n (fun _ : Unit => flatten f) armLabel fun _ => S.loc y-S.o| ≤
      ((n:ℝ)+1)⁻¹*((∑ x ∈ box (16*2^n), f (place n 0 x))/((2:ℝ)^n)^3) := by
  have hA' := Threshold.axial_pos hν (2^n)
  have hv : (0:ℝ) < ((2:ℝ)^n)^3 := by positivity
  have hy' : y ∈ S.panel n := place_panel hr hy
  have h := window_close (T := fun x => response S.graph 1 x y)
    (J := fun x => twoPoint ν (x-(S.loc y-S.o))) hs hM hf hr fun x hx => by
      have := hw.pair x hx y hy'
      rwa [sub_sub_sub_cancel_right]
  rw [leg_sum hν hA]
  have e₁ : (medium hν n (full S) (full_nonneg S)).one f 1 y = (∑ x : S.I, f (place n S.o (S.loc x))*
      response S.graph 1 x y)/(((2:ℝ)^n)^3*axial ν (2^n)) := rfl
  have e₂ : (∑ x ∈ box (16*2^n), flatten f (point n x)*twoPoint ν (x-(S.loc y-S.o))) =
      ∑ x ∈ box (16*2^n), f (place n 0 x)*twoPoint ν (x-(S.loc y-S.o)) :=
    Finset.sum_congr rfl fun x _ => by rw [place_point]; rfl
  rw [e₁,e₂,← div_eq_inv_mul,← sub_div,abs_div,abs_of_pos (mul_pos hv hA'),div_le_iff₀ (mul_pos hv hA')]
  refine h.trans_eq ?_
  field_simp

/-- The mark of an arrival state with full radii and the word of the free state. -/
theorem two_close (hν : IsFreeBoundaryState betaChi ν) {S : Arrival} (hs : S.Ready M n) (hM : 16 ≤ M) (hw : Legs ν n S)
    (hf : Window f r) (hh : Window h r) (hr : r < 16) (hA : Bump (flatten f) K 16) (hB : Bump (flatten h) K 16)
    {y : S.I} (hy : ‖place n S.o (S.loc y)‖ ≤ r) :
    |(medium hν n (full S) (full_nonneg S)).two f h 1 y-smear ν n ![flatten f,flatten h] crossLabel (fun _ => S.loc y-S.o)/2| ≤
      ((n:ℝ)+1)⁻¹*((∑ x ∈ box (16*2^n), f (place n 0 x))/((2:ℝ)^n)^3*((∑ x ∈ box (16*2^n), h (place n 0 x))/((2:ℝ)^n)^3)) := by
  have hA' := Threshold.axial_pos hν (2^n)
  have hB' := amplitude_pos hν (2^n)
  have hv : (0:ℝ) < ((2:ℝ)^n)^3 := by positivity
  have hy' : y ∈ S.panel n := place_panel hr hy
  let z := S.loc y-S.o
  let e := axial ν (2^n)*amplitude ν (2^n)/((n:ℝ)+1)
  let T (x w : S.I) := pairResponse S.graph 1 x w y
  -- first the second leg, then the first one
  have h₁ (x : S.I) (hx : x ∈ S.panel n) := window_close (T := T x) (e := e)
    (J := fun w => vertex ν (S.loc x-S.o) w z) hs hM hh hr fun w hw' => by
      have := hw.marked x hx w hw' y hy'
      have hvx := vertex_shift hν S.o (S.loc x-S.o) (S.loc w-S.o) z
      rw [add_sub_cancel,add_sub_cancel,add_sub_cancel] at hvx
      rw [← hvx]
      exact this
  have h₂ := window_close (T := fun x => ∑ w : S.I, h (place n S.o (S.loc w))*T x w)
    (J := fun x => ∑ w ∈ box (16*2^n), h (place n 0 w)*vertex ν x w z) hs hM hf hr h₁
  rw [cross_sum hν hA hB]
  have e₁ : (medium hν n (full S) (full_nonneg S)).two f h 1 y = ((∑ x : S.I, f (place n S.o (S.loc x))*
      ∑ w : S.I, h (place n S.o (S.loc w))*T x w)/2)/((((2:ℝ)^n)^3)^2*axial ν (2^n)*amplitude ν (2^n)) := by
    change ((∑ x : S.I, ∑ w : S.I, f (place n S.o (S.loc x))*h (place n S.o (S.loc w))*T x w)/2)/_ = _
    simp only [Finset.mul_sum,mul_assoc]
  have e₂ : (∑ x ∈ box (16*2^n), ∑ w ∈ box (16*2^n), flatten f (point n x)*(flatten h (point n w)*vertex ν x w z)) =
      ∑ x ∈ box (16*2^n), f (place n 0 x)*∑ w ∈ box (16*2^n), h (place n 0 w)*vertex ν x w z := by
    simp only [Finset.mul_sum,flatten,← place_point]
  have hu : 0 < (((2:ℝ)^n)^3)^2*axial ν (2^n)*amplitude ν (2^n) := by positivity
  change |_-((((2:ℝ)^n)^6*(axial ν (2^n)*amplitude ν (2^n)))⁻¹*_)/2| ≤ _
  rw [e₁,e₂]
  set X := ∑ x : S.I, f (place n S.o (S.loc x))*∑ w : S.I, h (place n S.o (S.loc w))*T x w
  set Y := ∑ x ∈ box (16*2^n), f (place n 0 x)*∑ w ∈ box (16*2^n), h (place n 0 w)*vertex ν x w z
  set P := ∑ x ∈ box (16*2^n), f (place n 0 x)
  set Q := ∑ x ∈ box (16*2^n), h (place n 0 x)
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

/-- With full radii the local readings are uniformly close to the potential. -/
theorem slip_full {S : ℕ → Arrival} (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop)
    (W : World ν η 𝒰 v) (hT : Forked ν 𝒰 v α) (hS : ∀ i, (S i).Ready M (v i)) (hM : 16 ≤ M)
    (hw : ∀ i, Legs ν (v i) (S i)) (hρ : ρ < 16) (hf : Window f ρ) (hh : Window h ρ)
    (hε : 0 < ε) : ∀ᶠ i in (𝒰:Filter ℕ), ∀ y : (S i).I, ‖place (v i) (S i).o ((S i).loc y)‖ ≤ ρ →
      (medium hj.free (v i) (full (S i)) (full_nonneg _)).slip (clean (green ν v)) α f h 1 y ≤ ε := by
  have hν := hj.free
  let L : ℕ := 16
  have hL : ρ ≤ L := by norm_num [L]; exact hρ.le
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
    uniform_cross W hT ha hb hA hB L hε'] with i i₁ i₂ i₃ i₄ y hy
  have c₁ := one_close hν (hS i) hM (hw i) hf hρ hA hy
  have c₂ := two_close hν (hS i) hM (hw i) hf hh hρ hA hB hy
  have hp : place (v i) (S i).o ((S i).loc y) = WithLp.toLp 2 (point (v i) ((S i).loc y-(S i).o)) := by rw [place_shift,place_point]
  have hn : ‖point (v i) ((S i).loc y-(S i).o)‖ ≤ L := by
    rw [hp] at hy
    exact (flat_le (WithLp.toLp 2 (point (v i) ((S i).loc y-(S i).o)))).trans (hy.trans hL)
  have c₃ := i₃ _ hn
  have c₄ := i₄ _ hn
  have e₁ : Order.pot (clean (green ν v)) f (place (v i) (S i).o ((S i).loc y)) = magnet ν 𝒰 v (flatten f) (point (v i) ((S i).loc y-(S i).o)) := by
    rw [pot_clean hj hη hη' h𝒰,hp]
  have e₂ : Order.pot (clean (green ν v)) h (place (v i) (S i).o ((S i).loc y)) = magnet ν 𝒰 v (flatten h) (point (v i) ((S i).loc y-(S i).o)) := by
    rw [pot_clean hj hη hη' h𝒰,hp]
  change |_-Order.pot (clean (green ν v)) f (place (v i) (S i).o ((S i).loc y))|+
    |_-α*Order.pot (clean (green ν v)) f (place (v i) (S i).o ((S i).loc y))*Order.pot (clean (green ν v)) h (place (v i) (S i).o ((S i).loc y))| ≤ ε
  rw [e₁,e₂]
  have d₁ := abs_le.mp (c₁.trans i₁.le)
  have d₂ := abs_le.mp (c₂.trans i₂.le)
  have d₃ := abs_le.mp c₃
  have d₄ := abs_le.mp c₄
  have q₁ : |(medium hν (v i) (full (S i)) (full_nonneg _)).one f 1 y-magnet ν 𝒰 v (flatten f) (point (v i) ((S i).loc y-(S i).o))| ≤ ε/2 :=
    abs_le.mpr ⟨by linarith only [d₁.1,d₃.1],by linarith only [d₁.2,d₃.2]⟩
  have q₂ : |(medium hν (v i) (full (S i)) (full_nonneg _)).two f h 1 y-α*magnet ν 𝒰 v (flatten f) (point (v i) ((S i).loc y-(S i).o))*
      magnet ν 𝒰 v (flatten h) (point (v i) ((S i).loc y-(S i).o))| ≤ ε/2 :=
    abs_le.mpr ⟨by linarith only [d₂.1,d₄.1,hε],by linarith only [d₂.2,d₄.2,hε]⟩
  exact (add_le_add q₁ q₂).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
