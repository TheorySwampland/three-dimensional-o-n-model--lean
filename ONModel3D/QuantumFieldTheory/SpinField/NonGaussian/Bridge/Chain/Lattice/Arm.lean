module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Triple

/-! One leg window seen from a site. The reading is at most a constant times the square root of the axial value, also inside the window, and it converges to the convolution of the profile with the magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic (Label kernel)
open Harmonic.Limit (Joint value)
open Harmonic.Pair (profile)
open Harmonic.Spatial (point index)
open Harmonic.Volume (major integrable_major)
open Long.Margin (bulk)
open Long.Profile (Selected)
open Critical (mem_box_norm)
open scoped Topology
variable {ι : Type} {f : Filter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {η M : ℝ} {L : ℕ} {a : Point 2 → ℝ}

/-- The rescaled leg window paired with one spin at x. -/
def arm (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (a : Point 2 → ℝ) (x : Site) : ℝ :=
  ∑' y, leg ν n a y * twoPoint ν (y-x)

theorem arm_bound (hν : IsFreeBoundaryState betaChi ν) (hη : 0 ≤ η) (ha : Bump a M L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, Selected ν η n → ∀ x ∈ box (L*2^n),
      arm ν n a x ≤ K * Real.sqrt (axial ν (2^n)) := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, 2*L ≤ 2^j := ⟨2*L,Nat.lt_two_pow_self.le⟩
  obtain ⟨C,hC,hc⟩ := bulk_le hν hη j
  have hM := ha.scale_nonneg
  refine ⟨M*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn hs x hx
  have hp : (0:ℝ) < 2^n := by positivity
  have hU := legUnit_pos hν n
  have hb := hc n hn hs
  have hsum : ∑ y ∈ box (L*2^n), twoPoint ν (y-x) ≤ boxSum ν (2^(n+j)) := by
    classical
    rw [← Finset.sum_image (f := twoPoint ν) (g := fun y => y-x) fun y _ z _ h => sub_left_injective h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ =>
      (Harmonic.Pair.positive hν .magnetic w).le
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    refine mem_box_norm.mpr ((norm_sub_le _ _).trans ((add_le_add (mem_box_norm.mp hy) (mem_box_norm.mp hx)).trans ?_))
    have h₁ : L*2^n+L*2^n ≤ 2^(n+j) := by
      rw [pow_add,mul_comm (2^n) (2^j)]
      nlinarith only [hj,Nat.pos_of_ne_zero (pow_ne_zero n (two_ne_zero (α := ℕ)))]
    exact_mod_cast h₁
  have hbox : boxSum ν (2^(n+j)) ≤ C*legUnit ν n^2/((2:ℝ)^n)^3 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hb
    rw [bulk,mul_comm]
    have h₀ : 0 ≤ boxSum ν (2^(n+j)) := (Finset.sum_nonneg fun y _ =>
      (Harmonic.Pair.positive hν .magnetic (y-x)).le).trans hsum
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ?_ 3) h₀
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n j)
  have he : arm ν n a x = ∑ y ∈ box (L*2^n), leg ν n a y * twoPoint ν (y-x) :=
    tsum_eq_sum fun y hy => by rw [leg_zero ha.support hy,zero_mul]
  rw [he]
  calc _ ≤ ∑ y ∈ box (L*2^n), M/legUnit ν n*twoPoint ν (y-x) := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ha.upper _) hU.le)
          (Harmonic.Pair.positive hν .magnetic _).le
    _ ≤ M/legUnit ν n*(C*legUnit ν n^2/((2:ℝ)^n)^3) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum.trans hbox) (by positivity)
    _ = M*C*Real.sqrt (axial ν (2^n)) := by
        rw [show legUnit ν n = ((2:ℝ)^n)^3*Real.sqrt (axial ν (2^n)) from rfl] at hU ⊢
        field_simp

def armLabel : Unit ⊕ Unit → Label := Sum.elim (fun _ => .plus) fun _ => .minus

theorem arm_kernel (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) (x z : Unit → Site) :
    kernel ν r armLabel (Sum.elim x z) = twoPoint ν (x ()-z ()) / axial ν r := by
  have h₁ : Harmonic.value ν armLabel (Sum.elim x z) = twoPoint ν (x ()-z ()) := by
    rw [Harmonic.value,Harmonic.product,Fintype.prod_sum_type,Fintype.prod_unique,Fintype.prod_unique,
      ← Dipole.corr_dipole hν,div_eq_mul_inv]
    rfl
  have h₂ : Harmonic.norm ν r armLabel = axial ν r := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_sum_type,Fintype.prod_unique,Fintype.prod_unique]
    exact Real.mul_self_sqrt (Threshold.axial_pos hν r).le
  rw [kernel,h₁,h₂]

theorem arm_smear (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (a : Point 2 → ℝ) (x : Site) :
    smear ν n (fun _ : Unit => a) armLabel (fun _ => x) = arm ν n a x / Real.sqrt (axial ν (2^n)) := by
  have hA := Threshold.axial_pos hν (2^n)
  have hs := Real.sqrt_pos.mpr hA
  rw [smear,arm,← (Equiv.funUnique Unit Site).tsum_eq fun y => leg ν n a y * twoPoint ν (y-x),
    ← tsum_div_const,← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [integrand,arm_kernel hν,Fintype.prod_unique,Fintype.card_unit,pow_one]
  change (((2:ℝ)^n)^3)⁻¹*(a (point n (y ()))*(twoPoint ν (y ()-x)/axial ν (2^n))) =
    a (point n (y ()))/(((2:ℝ)^n)^3*Real.sqrt (axial ν (2^n)))*twoPoint ν (y ()-x)/Real.sqrt (axial ν (2^n))
  have h := Real.sq_sqrt hA.le
  field_simp
  rw [h]

theorem arm_value [f.NeBot] (h : Joint ν η f v) {X Z : Point 2} (hX : X ≠ Z) :
    value ν f v armLabel (Sum.elim (fun _ => X) fun _ => Z) = profile ν f v .magnetic (X-Z) := by
  have hi : Function.Injective (Sum.elim (fun _ : Unit => X) fun _ : Unit => Z) :=
    Sum.elim_injective.mpr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => hX⟩
  refine tendsto_nhds_unique (h.point armLabel hi) ?_
  have hs := Harmonic.Pair.subtract h .magnetic hX (x := fun i => index (v i) X) (y := fun i => index (v i) Z)
    (Harmonic.Spatial.grid_limit h.grows tendsto_const_nhds)
    (Harmonic.Spatial.grid_limit h.grows tendsto_const_nhds)
  refine hs.congr fun i => ?_
  rw [Harmonic.Limit.sample,show index (v i) ∘ Sum.elim (fun _ : Unit => X) (fun _ : Unit => Z) =
    Sum.elim (fun _ => index (v i) X) (fun _ => index (v i) Z) by funext j; cases j <;> rfl,arm_kernel h.free]
  rfl

/-- The normalised arm converges to the convolution with the magnetic profile at every point. -/
theorem arm_limit [f.NeBot] (h : Joint ν η f v) (hη : 0 ≤ η) (hc : Continuous a) (ha : Bump a M L) (Z : Point 2) :
    Tendsto (fun i => arm ν (v i) a (index (v i) Z) / Real.sqrt (axial ν (2^(v i)))) f
      (𝓝 (∫ X, a X * profile ν f v .magnetic (X-Z))) := by
  obtain ⟨C,hC,hb⟩ := pair_bound h.free hη
  let e := MeasurableEquiv.funUnique Unit (Point 2)
  have he : MeasurePreserving e := volume_preserving_funUnique Unit (Point 2)
  let r := (L:ℝ)+2+‖Z‖
  have hI : IntegrableOn (fun X : Unit → Point 2 => major (9*C) (X ()-Z)) (Metric.closedBall 0 ((L:ℝ)+1)) := by
    have h₁ : Integrable ((Metric.ball (0 : Point 2) r).indicator (major (9*C))) :=
      (integrable_major (9*C) r).integrable_indicator measurableSet_ball
    have h₂ := (he.integrable_comp_emb e.measurableEmbedding).mpr (h₁.comp_sub_right Z)
    refine h₂.integrableOn.congr_fun (fun X hX => ?_) measurableSet_closedBall
    change (Metric.ball (0 : Point 2) r).indicator (major (9*C)) (X ()-Z) = _
    refine indicator_of_mem (mem_ball_zero_iff.mpr ?_) _
    have h₃ := (norm_le_pi_norm X ()).trans (mem_closedBall_zero_iff.mp hX)
    have h₄ := norm_sub_le (X ()) Z
    unfold r
    linarith only [h₃,h₄]
  have hs := (smear_limit h (p := fun _ : Unit => a) (l := Unit) (Nat.cast_nonneg L) (fun _ => hc)
    (fun _ => ha.support) armLabel (z := fun i _ => index (v i) Z) (Z := fun _ => Z)
    (fun _ => Harmonic.Spatial.grid_limit h.grows tendsto_const_nhds) (fun _ _ _ => rfl) hI (fun X => by
      change 0 ≤ major (9*C) (X ()-Z)
      unfold major
      positivity) (by
      filter_upwards [h.grows.eventually hb,h.selected] with i hi hsel X _ hX _
      rw [arm_kernel h.free]
      exact pair_cells hC (hi hsel) ((Sum.elim_injective.mp hX).2.2 () ()))).2
  simp_rw [arm_smear h.free] at hs
  have hg : ∫ X : Unit → Point 2, weighted ν f v (fun _ => a) armLabel (Sum.elim X fun _ => Z) =
      ∫ X, a X * profile ν f v .magnetic (X-Z) := by
    rw [← he.integral_comp e.measurableEmbedding]
    refine integral_congr_ae ?_
    filter_upwards [ae_separated (κ := Unit) (l := Unit) (Z := fun _ => Z) fun _ _ _ => rfl] with X hX
    have hne : X () ≠ Z := (Sum.elim_injective.mp hX).2.2 () ()
    have hx : X = fun _ => X () := funext fun _ => rfl
    rw [weighted,Fintype.prod_unique,hx,arm_value h hne]
    rfl
  rwa [hg] at hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
