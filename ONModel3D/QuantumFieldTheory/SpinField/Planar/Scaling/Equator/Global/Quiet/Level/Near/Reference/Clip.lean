module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-! Keep the testing operator in the commutant fixed while the
background changes. The cost relative to that background then
converges. An additional Gibbs test controls differences of two
bounded perturbations before the clipping limit is taken. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Filter Real Set NormedSpace
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω η x : H} {a b C : ℝ} {L : H → ℝ}

theorem covers_limit {z : ℕ → H} {F : ℕ → H → ℝ}
    (hz : Tendsto z atTop (𝓝 η)) (hn : ∀ᶠ n in atTop, ‖z n‖ = 1)
    (hf : ∀ {y : ℕ → H} {v : H}, Tendsto y atTop (𝓝 v) →
      Tendsto (fun n => F n (y n)) atTop (𝓝 (L v)))
    (hh : ∀ᶠ n in atTop, Covers M Ω (z n) a (F n)) : Covers M Ω η a L := by
  intro Y hY hy
  let v := fun n => Y (z n)
  let y := fun n => normalize (v n)
  have hv : Tendsto v atTop (𝓝 (Y η)) := (Y.continuous.tendsto _).comp hz
  have ht : Tendsto y atTop (𝓝 (Y η)) := normalized_limit hv hy
  have he : ∀ᶠ n in atTop, ‖y n‖ = 1 ∧ ‖z n‖ = 1 ∧ Prepares M (z n) (y n) (2*‖Y‖) ∧
      Pays M Ω (y n) (a * price M (z n) (y n) + F n (y n)) := by
    filter_upwards [hn,hh,hv.norm.eventually_const_lt (show (1:ℝ)/2 < ‖Y η‖ by rw [hy]; norm_num)]
      with n hu h h₀
    have h₁ : 0 < ‖v n‖ := by linarith only [h₀]
    have h₂ : ‖v n‖⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ h₁]; linarith only [h₀]
    let Z := ((‖v n‖⁻¹:ℝ):ℂ) • Y
    have hZ : Z ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hY _
    have hb : ‖Z‖ ≤ 2*‖Y‖ := by
      unfold Z
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr h₁).le]
      exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
    have hz' : Z (z n) = y n := by
      unfold Z
      rw [_root_.smul_apply,Complex.coe_smul]
      rfl
    have hv' : ‖Z (z n)‖ = 1 := by rw [hz']; exact norm_normalize (norm_ne_zero_iff.mp h₁.ne')
    rw [← hz']
    exact ⟨hv',hu,bounded hZ hb hv',h Z hZ hv'⟩
  have hp := moving ht hz (he.mono fun n h => ⟨h.1,h.2.1,h.2.2.1⟩)
  exact pays_limit ht ((hp.const_mul a).add (hf ht)) (he.mono fun n h => h.2.2.2)

def minor (M : VonNeumannAlgebra H) (Ω : H) (f : H → ℝ) : Prop :=
  ∀ {x : H} {C : ℝ}, ‖x‖ = 1 → Prepares M Ω x C → f x ≤ price M Ω x

theorem Covers.trim {K : H → ℝ} {r F D : ℝ}
    (h : Covers M Ω η 1 (fun x => L x - F)) (hr : 1 < r)
    (hl : Continuous L) (hk : Continuous K)
    (ht : minor M Ω (fun x => r * (L x - K x) - D)) :
    Covers M Ω η (r/(r-1)) (fun x => (r * (K x - F) + D)/(r-1)) := by
  intro Y hY hy
  have hp := h Y hY hy
  have hg := hp.lower ((continuous_const.mul (hl.sub hk)).sub continuous_const) ht
  refine hp.mono ?_
  change r * (L (Y η) - K (Y η)) - D ≤ 1 * price M η (Y η) + (L (Y η) - F) at hg
  change _ ≤ r / (r - 1) * price M η (Y η) + (r * (K (Y η) - F) + D) / (r - 1)
  rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ (sub_pos.mpr hr)]
  linarith only [hg]

theorem minor_limit {F : ℕ → H → ℝ} (h : ∀ᶠ n in atTop, minor M Ω (F n))
    (hf : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (L x))) : minor M Ω L :=
  fun {_ _} hx hp => le_of_tendsto (hf _) (h.mono fun _ hn => hn hx hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

/-! Clipping the background. For every fixed multiplier greater
than one the log partition of the difference of two late clips is
at most one. This constant disappears when the multiplier diverges. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Filter Real
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω η x : H} {C D F v : ℝ}
    {L : ℕ → H → ℝ} {z : ℕ → H} {A : ℕ → ℝ}

private theorem scale_limit (a b : ℝ) :
    Tendsto (fun r : ℝ => r/(r-1)*a + (r*b+1)/(r-1)) atTop (𝓝 (a+b)) := by
  have h : Tendsto (fun r : ℝ => r-1) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have ht := (tendsto_const_nhds (x := a+b+1)).div_atTop h
  have hu := ht.const_add (a+b)
  rw [add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with r hr
  have he := (sub_pos.mpr hr).ne'
  field_simp
  ring

theorem clip_bound (hΩ : ‖Ω‖ = 1) (hη : ‖η‖ = 1) (hx : ‖x‖ = 1)
    (ho : Prepares M Ω x C) (hp : Prepares M η x D)
    (hz : Tendsto z atTop (𝓝 η)) (hn : ∀ n, ‖z n‖ = 1) (ha : Tendsto A atTop (𝓝 F))
    (hl : ∀ n, Continuous (L n)) (hv : Tendsto (fun n => L n x) atTop (𝓝 v))
    (hm : ∀ n, minor M Ω (fun y => L n y - A n))
    (hu : ∀ n, Covers M Ω (z n) 1 (fun y => L n y - A n))
    (ht : ∀ r : ℝ, 1 < r → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      minor M Ω (fun y => r * (L n y - L m y) - 1)) :
    v-F ≤ price M Ω x ∧ price M Ω x ≤ price M η x + (v-F) := by
  refine ⟨le_of_tendsto' (hv.sub ha) (fun n => hm n hx ho),?_⟩
  refine ge_of_tendsto (scale_limit (price M η x) (v-F)) ?_
  filter_upwards [eventually_gt_atTop 1] with r hr
  have hs : Tendsto (fun m => r/(r-1)*price M η x + (r*(L m x-F)+1)/(r-1))
      atTop (𝓝 (r/(r-1)*price M η x + (r*(v-F)+1)/(r-1))) :=
    ((((hv.sub_const F).const_mul r).add_const 1).div_const (r-1)).const_add _
  refine ge_of_tendsto hs ?_
  filter_upwards [ht r hr] with m hmn
  have hh : Covers M Ω η (r/(r-1)) (fun y => (r*(L m y-F)+1)/(r-1)) := by
    refine covers_limit (F := fun n y => (r*(L m y-A n)+1)/(r-1)) hz (.of_forall hn)
      (fun {_ _} hy => ?_) ?_
    · exact ((((((hl m).tendsto _).comp hy).sub ha).const_mul r).add_const 1).div_const (r-1)
    exact hmn.mono fun n hh => (hu n).trim hr (hl n) (hl m) hh
  exact (hh.apply (by fun_prop) hη hx hp).upper hΩ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference
end
