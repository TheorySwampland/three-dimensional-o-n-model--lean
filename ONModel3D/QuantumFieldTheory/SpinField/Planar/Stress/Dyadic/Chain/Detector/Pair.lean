module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Detector.Score

/-! # The exact two-probe translation identity -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory ProbabilityTheory Posterior
namespace Detector

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Label → Fin 2 → Ω → ℝ}

local notation "Noise" => (I × Fin 2 → ℝ)

open scoped Classical

def change (x : I → Point 2) (J : Jet) (V : I → Label → Fin 2 → Ω → ℝ)
    (u : I × Fin 2) (ω : Ω) :=
  ∑ b, value (globalProbe (x u.1) b) (J (x u.1)) * V u.1 b u.2 ω

omit [Fintype I] in
theorem change_integrable (x : I → Point 2) (J : Jet)
    (hS : ∀ t, Window ν (S t)) (hV : ∀ i b j, Window ν (V i b j)) (u v : I × Fin 2) :
    Integrable (fun ω => change x J V u ω * S v ω) ν.toMeasure := by
  simp only [change, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun b _ =>
    ((hV u.1 b u.2).mul (hS v)).integrable.const_mul _

theorem change_balance (x : I → Point 2) (J : Jet)
    (hS : ∀ t, Window ν (S t)) (hV : ∀ i b j, Window ν (V i b j)) (u v : I × Fin 2) :
    (∑ i, ∑ b, value (globalProbe (x i) b) (J (x i)) * pickup ν S V i b u v) =
      ∫ ω, change x J V u ω * S v ω ∂ν.toMeasure := by
  rw [Finset.sum_eq_single_of_mem u.1 (Finset.mem_univ _) (fun i _ hi => by simp [pickup, hi])]
  simp only [change, Finset.sum_mul, mul_assoc, pickup, ↓reduceIte]
  rw [integral_finsetSum Finset.univ (f := fun b ω =>
    value (globalProbe (x u.1) b) (J (x u.1)) * (V u.1 b u.2 ω * S v ω))
    (fun b _ => ((hV u.1 b u.2).mul (hS v)).integrable.const_mul _)]
  simp_rw [integral_const_mul]

def marked (x : I → Point 2) (J : Jet) (ν : ProbabilityMeasure Ω)
    (S : I × Fin 2 → Ω → ℝ) (V : I → Label → Fin 2 → Ω → ℝ)
    (u v : I × Fin 2) (p : Ω × Noise) : ℝ :=
  (Table.ofPosterior x ν S V (output S p)).positionSum J * (output S p u * output S p v)

theorem position_pair (x : I → Point 2) (J : Jet)
    (hS : ∀ t, Window ν (S t)) (hV : ∀ i b j, Window ν (V i b j)) (u v : I × Fin 2) :
    Integrable (marked x J ν S V u v) (joint ν I).toMeasure ∧
    (∫ p, marked x J ν S V u v p ∂(joint ν I).toMeasure) =
      ∫ ω, change x J V u ω * S v ω + S u ω * change x J V v ω ∂ν.toMeasure := by
  let d := fun i b => value (globalProbe (x i) b) (J (x i))
  let F (i : I) (b : Label) := fun p : Ω × Noise =>
    d i b * (sampledScore ν S V i b p * (output S p u * output S p v))
  have he : marked x J ν S V u v = fun p => ∑ i, ∑ b, F i b p := by
    funext p
    simp only [marked, Table.positionSum, Table.read, Finset.sum_mul, mul_assoc]
    rfl
  have hf (i b) : Integrable (F i b) (joint ν I).toMeasure :=
    (score_pair hS hV i b u v).1.const_mul _
  have hg (i) : Integrable (fun p => ∑ b, F i b p) (joint ν I).toMeasure :=
    integrable_finsetSum _ fun b _ => hf i b
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hg i, ?_⟩
  have hh (i) : (∫ p, ∑ b, F i b p ∂(joint ν I).toMeasure) =
      ∑ b, d i b * (pickup ν S V i b u v + pickup ν S V i b v u) := by
    rw [integral_finsetSum _ (fun b _ => hf i b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold F
    rw [integral_const_mul, (score_pair hS hV i b u v).2]
  rw [integral_finsetSum _ (fun i _ => hg i)]
  simp only [hh, d, mul_add, Finset.sum_add_distrib, change_balance x J hS hV]
  simp_rw [mul_comm (S u _) (change x J V v _)]
  exact (integral_add (change_integrable x J hS hV u v) (change_integrable x J hS hV v u)).symm

omit [Fintype I] [MeasurableSpace Ω] in
theorem change_zero (x : I → Point 2) (J : Jet) (V : I → Label → Fin 2 → Ω → ℝ)
    (v : I × Fin 2) (h : J (x v.1) = 0) (ω : Ω) :
    change x J V v ω = 0 := by simp [change, h, value]

omit [Fintype I] [MeasurableSpace Ω] in
theorem change_translation (x : I → Point 2) (J : Jet) (V : I → Label → Fin 2 → Ω → ℝ)
    (u : I × Fin 2) {s : ℝ} (h : J (x u.1) = translation (s • Pi.single 0 1)) (ω : Ω) :
    change x J V u ω = s * V u.1 (0,0) u.2 ω := by
  rw [change, Finset.sum_eq_single_of_mem (0,0) (Finset.mem_univ _)]
  · simp [h, value, globalProbe, translation, probe]
  rintro ⟨a, b⟩ _ hab
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := fun he => hab (by rw [he])
    simp [h, value, globalProbe, translation, probe, hb]
  simp [h, value, globalProbe, translation, probe, ha]

theorem position_translation (x : I → Point 2) (J : Jet)
    (hS : ∀ t, Window ν (S t)) (hV : ∀ i b j, Window ν (V i b j)) (u v : I × Fin 2)
    {s : ℝ} (hu : J (x u.1) = translation (s • Pi.single 0 1)) (hv : J (x v.1) = 0) :
    Integrable (marked x J ν S V u v) (joint ν I).toMeasure ∧
    (∫ p, marked x J ν S V u v p ∂(joint ν I).toMeasure) =
      s * ∫ ω, V u.1 (0,0) u.2 ω * S v ω ∂ν.toMeasure := by
  simpa only [change_translation x J V u hu, change_zero x J V v hv, mul_zero, add_zero,
    mul_assoc, integral_const_mul] using position_pair x J hS hV u v

end Detector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
