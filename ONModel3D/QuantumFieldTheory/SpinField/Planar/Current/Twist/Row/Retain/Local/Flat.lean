module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Damage

/-! Full-radius kernel comparisons and small terminal damage give
the first marked limit at the actual arrival radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

open MeasureTheory Filter NonGaussian Bridge Threshold
open Long.Cone.State (Window green)
open Long.Cone.Order (Flat clean)
open Long.Cone.Local (drift_lost drift_small)
open Bridge.Chain.Local (World Forked)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open Qualification (amplitude)
open Arrival
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α ρ p C : ℝ} {v : ℕ → ℕ}
  {𝒰 : Ultrafilter ℕ} {M : ℕ} {S : ℕ → Arrival}

/-- The local legs and marks approach the potential when the loss of the radii vanishes. -/
theorem flat_of_lost (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop)
    (W : World ν η 𝒰 v) (hT : Forked ν 𝒰 v α) (hw : ∀ i, Legs ν (v i) (S i))
    (hS : ∀ i, (S i).Ready M (v i)) (hM : 16 ≤ M) (hρ : ρ < 16)
    (hl : ∀ f h, Window f ρ → Window h ρ → Tendsto (fun i => (medium hj.free (v i) (full (S i)) (full_nonneg _)).lost ρ f h (S i).q) 𝒰 (𝓝 0)) :
    Flat 𝒰 (media hj.free v S fun i => (hS i).nonneg) (clean (green ν v)) α ρ := by
  have hC : (0:ℝ) < 32^3 := by norm_num
  have hc (i : ℕ) := count_box hj.free (hS i) hM hρ
  refine ⟨⟨32^3,.of_forall hc⟩,fun w hw' => riemann_box (hj.grows.mono_left h𝒰) hS hM hw' hρ,fun f h hf hh => ?_⟩
  have hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰:Filter ℕ), (media hj.free v S (fun i => (hS i).nonneg) i).drift (clean (green ν v)) α ρ f h (S i).q ≤
      ENNReal.ofReal ε+(medium hj.free (v i) (full (S i)) (full_nonneg _)).lost ρ f h (S i).q := fun ε hε => by
    filter_upwards [slip_full hj hη hη' h𝒰 W hT hS hM hw hρ hf hh (div_pos hε hC)] with i i₁
    let N := medium hj.free (v i) (full (S i)) (full_nonneg _)
    have h₁ : N.drift (clean (green ν v)) α ρ f h (S i).q ≤ _ := drift_lost N hf.nonneg hh.nonneg (hS i).nonneg (hS i).upper
    exact h₁.trans (add_le_add_left (drift_small N hC hε.le i₁ (hc i)) _)
  refine ENNReal.tendsto_nhds_zero.mpr fun e he => ?_
  obtain ⟨δ,hδ,hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ+ENNReal.ofReal δ ≤ e := by
    rcases eq_or_ne e ⊤ with rfl | ht
    · exact ⟨1,one_pos,le_top⟩
    · have := ENNReal.toReal_pos he.ne' ht
      refine ⟨e.toReal/2,half_pos this,?_⟩
      rw [← ENNReal.ofReal_add (half_pos this).le (half_pos this).le,add_halves,ENNReal.ofReal_toReal ht]
  filter_upwards [hd δ hδ,ENNReal.tendsto_nhds_zero.mp (hl f h hf hh) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)] with i i₁ i₂
  exact i₁.trans ((add_le_add_right i₂ _).trans hδe)

/-- The local legs and marks of arrival states with vanishing relative damage approach the potential. -/
theorem flat_arrival (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop)
    (W : World ν η 𝒰 v) (hT : Forked ν 𝒰 v α) (hw : ∀ i, Legs ν (v i) (S i)) (hM : 16 ≤ M) (hS : ∀ i, (S i).Ready M (v i))
    (hρ : ρ < 16) (hC : 0 ≤ C) (hwd : ∀ᶠ i in (𝒰:Filter ℕ), NearLeg.width ν p (v i) ≤ C*amplitude ν (2^(v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰:Filter ℕ), (S i).Small ν p (v i) ε) :
    Flat 𝒰 (media hj.free v S fun i => (hS i).nonneg) (clean (green ν v)) α ρ := by
  have hν := hj.free
  refine flat_of_lost hj hη hη' h𝒰 W hT hw hS hM hρ fun f h hf hh => ?_
  obtain ⟨A,hA,ha⟩ := lost_damage (M := M) (p := p) hν hρ hC hf hh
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
  refine (ha (full (S i)) (v i) (full_ready (hS i)) h₁ (S i).q (hS i).nonneg (hS i).upper).trans (le_trans ?_ hδe)
  have hA' := Threshold.axial_pos hν (2^(v i))
  have hu : 0 < (((2:ℝ)^(v i))^3)^2*axial ν (2^(v i)) := by positivity
  have h₄ := Calm.state_harm hν (hS i) hε.le h₂
  change _*ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans ?_
  have h₅ : Long.Margin.bulk ν (v i) ≤ D*((((2:ℝ)^(v i))^3)^2*axial ν (2^(v i))) := by
    have h₆ := ((div_lt_iff₀ (mul_pos (by positivity) hA')).mp h₃).le
    rw [Long.Margin.bulk,Nat.cast_pow,Nat.cast_two]
    refine (mul_le_mul_of_nonneg_left h₆ (by positivity)).trans_eq ?_
    simp only [D]
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₅ hε.le) (by positivity)).trans ?_
  have h₇ : A/((((2:ℝ)^(v i))^3)^2*axial ν (2^(v i)))*(ε*(D*((((2:ℝ)^(v i))^3)^2*axial ν (2^(v i))))) = A/(A+1)*δ := by
    simp only [ε]
    field_simp
  rw [h₇]
  exact mul_le_of_le_one_left hδ.le ((div_le_one (by positivity)).mpr (by linarith only))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
