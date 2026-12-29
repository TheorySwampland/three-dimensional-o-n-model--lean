module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Axial
import NonzeroQFT.MomentBound
import NonzeroQFT.MomentTruncation
import Mathlib.Tactic.Linarith

/-! The finite-window tilted readings pass through the same field-law
limit by uniform integrability of their unnormalized integrands. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Real Set
open scoped Topology

variable {M : ℕ → FieldLaw 2} {Q : FieldLaw 2} {q f g : RealTest}

private theorem mesh_power (h : HasFieldLimit atTop M Q) (i : Fin 2) (f : RealTest) (k : ℕ) :
    ∃ C : ℝ, ∀ n,
      Integrable (fun ω => (ω (componentTest i f))^k) (M n).toMeasure ∧
      (∫ ω, (ω (componentTest i f))^k ∂(M n).toMeasure) ≤ C := by
  have ht := h.2 k (fun _ => componentTest i f)
  simp only [mixedMoment,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ht
  obtain ⟨C,hC⟩ := ht.2.2.isCompact_insert_range.bddAbove
  exact ⟨C,fun n => ⟨ht.2.1 n,hC (mem_insert_of_mem _ (mem_range_self n))⟩⟩

private theorem mesh_exp (h : HasFieldLimit atTop M Q) (hr : ∀ n, FirstZero.RegularLaw (M n))
    (hq : Collision.Window q) (t : ℝ) :
    ∃ C : ℝ, ∀ n, Integrable (fun ω => exp (t*field q ω)) (M n).toMeasure ∧
      (∫ ω, exp (t*field q ω) ∂(M n).toMeasure) ≤ C := by
  have ht := (Complex.continuous_re.tendsto _).comp (Collision.tendsto_moment h [q] [q])
  obtain ⟨B,hB⟩ := ht.isCompact_insert_range.bddAbove
  have hb (n) : (Collision.moment (M n) [q] [q]).re ≤ max 0 B :=
    (hB (mem_insert_of_mem _ (mem_range_self n))).trans (le_max_right _ _)
  exact ⟨_,fun n => field_gaussian (hr n) hq (le_max_left 0 B) (hb n) t⟩

private theorem tilted_mesh (h : HasFieldLimit atTop M Q) (hr : ∀ n, FirstZero.RegularLaw (M n))
    (hq : Collision.Window q) {v : Field 2 → ℝ} (hv : Continuous v)
    (h4 : ∃ B, ∀ n, Integrable (fun ω => (v ω)^4) (M n).toMeasure ∧
      (∫ ω, (v ω)^4 ∂(M n).toMeasure) ≤ B) :
    Tendsto (fun n => ∫ ω, v ω * exp (field q ω) ∂(M n).toMeasure)
      atTop (𝓝 (∫ ω, v ω * exp (field q ω) ∂Q.toMeasure)) := by
  obtain ⟨B,hB⟩ := h4
  obtain ⟨D,hD⟩ := mesh_exp h hr hq 4
  let a (ω : Field 2) := v ω * exp (field q ω)
  have ha : Continuous a := hv.mul (continuous_field q).rexp
  have hp (ω : Field 2) : (a ω)^2 ≤ (v ω)^4 + exp (4*field q ω) := by
    have he : exp (4*field q ω) = (exp (field q ω))^4 := by
      simpa only [nsmul_eq_mul,Nat.cast_ofNat] using Real.exp_nsmul (field q ω) 4
    dsimp only [a]
    rw [mul_pow,he]
    nlinarith only [sq_nonneg ((v ω)^2-(exp (field q ω))^2),sq_nonneg ((v ω)^2),
      sq_nonneg ((exp (field q ω))^2)]
  have hb (n) : Integrable (fun ω => (a ω)^2) (M n).toMeasure ∧
      (∫ ω, (a ω)^2 ∂(M n).toMeasure) ≤ B+D := by
    have hm := (hB n).1.add (hD n).1
    have hi := hm.mono_nonneg (ha.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hp)
    refine ⟨hi,(integral_mono hi hm hp).trans ?_⟩
    exact (integral_add (hB n).1 (hD n).1).trans_le (add_le_add (hB n).2 (hD n).2)
  exact NonzeroQFT.tendsto_integral_of_sq_bounds h.1 ha
    (NonzeroQFT.integrable_sq_and_integral_le_of_tendsto h.1 ha
      (fun n => (hb n).1) (fun n => (hb n).2)) hb

theorem partition_mesh (h : HasFieldLimit atTop M Q) (hr : ∀ n, FirstZero.RegularLaw (M n))
    (hq : Collision.Window q) :
    Tendsto (fun n => partition (M n) q) atTop (𝓝 (partition Q q)) := by
  simpa only [one_mul,partition] using tilted_mesh h hr hq (v := fun _ => 1)
    continuous_const ⟨1,fun _ => by simp⟩

theorem mean_mesh (h : HasFieldLimit atTop M Q) (hr : ∀ n, FirstZero.RegularLaw (M n))
    (hq : Collision.Window q) (_hf : Collision.Window f) :
    Tendsto (fun n => mean (M n) q f) atTop (𝓝 (mean Q q f)) :=
  (tilted_mesh h hr hq (continuous_field f) (mesh_power h 0 f 4)).div
    (partition_mesh h hr hq) (partition_pos (FirstZero.RegularLaw.of_limit hr h) hq).ne'

theorem transverse_mesh (h : HasFieldLimit atTop M Q) (hr : ∀ n, FirstZero.RegularLaw (M n))
    (hq : Collision.Window q) (_hf : Collision.Window f) (_hg : Collision.Window g) :
    Tendsto (fun n => transverse (M n) q f g) atTop (𝓝 (transverse Q q f g)) := by
  let v (ω : Field 2) := ω (componentTest 1 f)
  let u (ω : Field 2) := ω (componentTest 1 g)
  have hv : Continuous v := continuous_eval_const _
  have hu : Continuous u := continuous_eval_const _
  obtain ⟨B,hB⟩ := mesh_power h 1 f 8
  obtain ⟨D,hD⟩ := mesh_power h 1 g 8
  have hp (ω : Field 2) : (v ω * u ω)^4 ≤ (v ω)^8+(u ω)^8 := by
    rw [mul_pow]
    nlinarith only [sq_nonneg ((v ω)^4-(u ω)^4),sq_nonneg ((v ω)^4),sq_nonneg ((u ω)^4)]
  have h4 : ∃ C, ∀ n, Integrable (fun ω => (v ω*u ω)^4) (M n).toMeasure ∧
      (∫ ω, (v ω*u ω)^4 ∂(M n).toMeasure) ≤ C := by
    refine ⟨B+D,fun n => ?_⟩
    have hm := (hB n).1.add (hD n).1
    have hi := hm.mono_nonneg ((hv.mul hu).pow 4).aestronglyMeasurable
      (.of_forall fun ω => (even_two_mul 2).pow_nonneg (v ω*u ω)) (.of_forall hp)
    refine ⟨hi,(integral_mono hi hm hp).trans ?_⟩
    exact (integral_add (hB n).1 (hD n).1).trans_le (add_le_add (hB n).2 (hD n).2)
  exact (tilted_mesh h hr hq (hv.mul hu) h4).div
    (partition_mesh h hr hq) (partition_pos (FirstZero.RegularLaw.of_limit hr h) hq).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
