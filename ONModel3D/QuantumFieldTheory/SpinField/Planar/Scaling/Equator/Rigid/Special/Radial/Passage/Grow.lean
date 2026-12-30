module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Across
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For successively doubled windows, derivatives of order three and higher
are small between two positive heats. All orders tend to zero on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace

/-- The time tests on the increasing family of windows. -/
def expanding (r : ℝ) (hr : 0 < r) (n : ℕ) := profile (grow r hr n).val (grow r hr n).property

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H}
    {g : Germ R heat (Fin 3)} {A : ℝ → VonNeumannAlgebra H} {V : Motion H} {Ω : H}
    {r : ℝ} (d : Dilation g A Ω V 2) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))
    (hc : Clock (time R) heat)
local notation "Φ" => g.heated hR hT

include d hc

theorem double_norm (hr : 0 < r) (n j : ℕ) {a : ℝ} (ha : 0 < a) (v : H) :
    ‖(Φ).op (expanding r hr n j) a a v‖ = (2:ℝ)^(j+1) *
      ‖(Φ).op (expanding r hr (n+1) j) (2*a) (2*a) (V v)‖ := by
  have he : grow r hr (n+1) = ⟨2 * (grow r hr n).val,mul_pos two_pos (grow r hr n).property⟩ :=
    Subtype.ext (by change 2^(n+1) * r = 2 * (2^n * r); ring)
  have h := congrArg norm (profile_scale d hR hT hc (grow r hr n).property ha j v)
  rw [V.norm_map,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg two_pos.le] at h
  have h₁ : expanding r hr (n+1) j = profile (2 * (grow r hr n).val)
      (mul_pos two_pos (grow r hr n).property) j :=
    congrArg (fun z : {r : ℝ // 0 < r} => profile z.val z.property j) he
  rw [h₁]
  exact h

private theorem double_bound (hr : 0 < r) (n : ℕ) {j : ℕ} (hj : 3 ≤ j) {a : ℝ} (ha : 0 < a) :
    ‖(Φ).op (expanding r hr (n+1) j) a a‖ ≤ ‖(Φ).op (expanding r hr n j) (a/2) (a/2)‖ / 16 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨w,rfl⟩ := V.surjective v
  have h := double_norm d hR hT hc hr n j (half_pos ha) w
  rw [show 2*(a/2) = a by ring] at h
  have hp : (16:ℝ) ≤ 2^(j+1) :=
    (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_right₀ one_le_two (by omega))
  rw [V.norm_map,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<16),mul_comm _ 16]
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
    (h.ge.trans (((Φ).op _ _ _).le_opNorm _))

theorem series (ho : g.order = 3) (hr : 0 < r) : Series Φ atTop (expanding r hr) where
  dot _ _ := rfl
  small j hj := by
    obtain ⟨C,hC,h⟩ := (Φ).bound (profile r hr j)
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹:ℝ)) (by norm_num) (by norm_num)).mul_const C
    rw [zero_mul] at hl
    refine ⟨_,hl,.of_forall fun n => ?_⟩
    induction n with
    | zero =>
      intro s hs
      have he : grow r hr 0 = ⟨r,hr⟩ := Subtype.ext (by change 2^0 * r = r; ring)
      have h₁ := h s hs
      rw [show (Φ).order = 3 from ho,Real.rpow_neg hs.1.le,Real.rpow_natCast,← div_eq_mul_inv] at h₁
      have h₂ : expanding r hr 0 j = profile r hr j :=
        congrArg (fun z : {r : ℝ // 0 < r} => profile z.val z.property j) he
      rw [h₂,pow_zero,one_mul,mul_comm]
      exact (le_div_iff₀ (pow_pos hs.1 3)).mp h₁
    | succ n ih =>
      intro s hs
      have h₁ := ih (s/2) ⟨half_pos hs.1,(half_le_self hs.1.le).trans hs.2⟩
      refine (mul_le_mul_of_nonneg_left (double_bound d hR hT hc hr n hj hs.1) (pow_nonneg hs.1.le _)).trans ?_
      rw [pow_succ' (2⁻¹:ℝ) n]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2⁻¹) |>.trans_eq (mul_assoc _ _ _).symm)
      exact le_of_eq (by ring)

theorem expanding_vacuum (hΩ : ∀ t, time R t Ω = Ω) (hr : 0 < r) (j : ℕ) :
    Tendsto (fun n => (Φ).field hc (expanding r hr n j) ⟨Ω,fixed_orbit hΩ⟩) atTop (𝓝 0) := by
  let x n := (Φ).field hc (expanding r hr n j) ⟨Ω,fixed_orbit hΩ⟩
  have hstep (n : ℕ) : ‖x n‖ = (2:ℝ)^(j+1) * ‖x (n+1)‖ := by
    have hl : Tendsto (fun a : ℝ => 2 * a) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [mul_zero] using ((continuous_const_mul (2:ℝ)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with a ha using mul_pos two_pos ha
    have ht (k : ℕ) := (Φ).field_tendsto hc (expanding r hr k j) ⟨Ω,fixed_orbit hΩ⟩
    refine tendsto_nhds_unique ((ht n).norm.congr' ?_) (((ht (n+1)).norm.comp hl).const_mul ((2:ℝ)^(j+1)))
    filter_upwards [self_mem_nhdsWithin] with a ha
    have h₁ := double_norm d hR hT hc hr n j ha Ω
    rw [d.vacuum] at h₁
    exact h₁
  have hbound (n : ℕ) : ‖x n‖ ≤ (2⁻¹:ℝ)^n * ‖x 0‖ := by
    induction n with
    | zero => rw [pow_zero,one_mul]
    | succ n ih =>
      have hp : (2:ℝ) ≤ 2^(j+1) := le_self_pow₀ one_le_two (by omega)
      rw [pow_succ',mul_assoc,inv_mul_eq_div,le_div_iff₀ two_pos,mul_comm]
      exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ((hstep n).ge.trans ih)
  apply squeeze_zero_norm hbound
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹:ℝ)) (by norm_num) (by norm_num)).mul_const ‖x 0‖

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
