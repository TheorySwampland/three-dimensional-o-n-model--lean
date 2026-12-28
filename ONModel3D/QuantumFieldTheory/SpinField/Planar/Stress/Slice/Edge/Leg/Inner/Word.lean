module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Density

/-! # Local magnetic words with the chosen test evaluated at the center -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

def tests (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (k : Fin n) : Coeff n :=
  fun l b => testWeight f A (fun _ => 1) l b ∘ pin k

def word (K : Kernel 2) (Δ : ℝ) (t : Spacing) (f : Fin n → SpinTest 2) (A : Point 2 → Tensor)
    (k : Fin n) (l : Fin n → Fin 2) (b : Fin 3 × Fin 3)
    (j : Fin 3) (s : Bool) (i : Fin 2) (Y : Config 2 (n+1)) : ℝ :=
  t.val ^ (2*Δ) * term K t (tests f A k) l b j s i Y

structure Support (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (R U : ℝ) : Prop where
  radius_pos : 0 < R
  nonneg : 0 ≤ U
  bound : ∀ k l b Y, |tests f A k l b Y| ≤ U
  location : ∀ k l b Y, tests f A k l b Y ≠ 0 → ‖pin k Y‖ ≤ R

theorem supports (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    ∃ R U, Support f A R U := by
  obtain ⟨L,U,hL,hU,hw⟩ := testWeight_window hf hA
  obtain ⟨R,hR,hr⟩ := hL.isBounded.exists_pos_norm_le
  refine ⟨R, U, hR, hU, fun k l b Y => ?_, fun k l b Y hne => ?_⟩
  · by_cases h : tests f A k l b Y = 0
    · simpa [h] using hU
    exact (hw (fun _ => 1) l b (pin k Y) (by simp) h).2.1
  · exact hr _ (hw (fun _ => 1) l b (pin k Y) (by simp) hne).1

theorem word_measurable (hMom : RepresentsCompactMoments μ K) (hk : Conformal K Δ)
    (t : Spacing) (hA : IsWindow A) (k : Fin n) (l : Fin n → Fin 2)
    (b : Fin 3 × Fin 3) (j : Fin 3) (s : Bool) (i : Fin 2) :
    AEStronglyMeasurable (word K Δ t f A k l b j s i) volume := by
  let L : Fin (n+2) → Fin 2 := Fin.cons i (Fin.cons i l)
  have ht : 0 < t.val := t.property
  have hu : (Real.sqrt 2 * t.val) • faceDirection j s ≠ 0 :=
    smul_ne_zero (by positivity) (faceDirection_ne_zero _ _)
  have hl := Insertion.local_pair hk L (Insertion.magnetic_locallyIntegrable hMom L) hu
  have hm := volume_preserving_piFinSuccAbove (n := n) (fun _ => Point 2) 0
  have he := hl.aestronglyMeasurable.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
  have hw : Continuous (tests f A k l b) :=
    (continuous_testWeight hA continuous_const f l b).comp (pin_continuous k)
  refine aestronglyMeasurable_const.mul (hw.aestronglyMeasurable.mul ?_)
  exact he

variable {U : ℝ}

private theorem scaled_sq (t : Spacing) (Δ : ℝ) (w x : ℝ) :
    (t.val ^ (2*Δ) * (w*x))^2 = t.val ^ (4*Δ) * (|w| * |x|)^2 := by
  rw [mul_pow, ← Real.rpow_mul_natCast t.property.le _ 2,
    Nat.cast_two, show 2*Δ*2 = 4*Δ by ring, ← abs_mul, sq_abs]

theorem word_sq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (t : Spacing) (htest : Support f A R U)
    (k : Fin n) (l : Fin n → Fin 2) (b : Fin 3 × Fin 3) (j : Fin 3) (s : Bool) (i : Fin 2) :
    let v := (Real.sqrt 2 * t.val) • faceDirection j s
    ∀ᵐ Y, word K Δ t f A k l b j s i Y ^ 2 ≤
      ((U * count (n+2) 1)^2 * (4 * ((n+3:ℕ):ℝ)^n)) * (t.val ^ (4*Δ) * density (4*Δ) v Y) := by
  intro v
  have hp : 0 < 2*Δ := by linarith [h.lower]
  have hv : v ≠ 0 := smul_ne_zero (mul_ne_zero (by positivity) t.property.ne')
    (faceDirection_ne_zero j s)
  filter_upwards [kernel_bound hν hS h v hv (Fin.cons i (Fin.cons i l))] with Y hy
  have hm := mul_le_mul (htest.bound k l b Y) hy (abs_nonneg _) htest.nonneg
  rw [word, term, scaled_sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
    (Real.rpow_nonneg t.property.le _)).trans ?_
  have hh := density_sq hp v Y
  rw [show 2*(2*Δ) = 4*Δ by ring] at hh
  rw [← mul_assoc U, mul_pow (U * count (n+2) 1)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    (Real.rpow_nonneg t.property.le _)).trans_eq (by ring)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
