module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.L2
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! Transfer the odd and centered mirror bounds to predictions on a
distant wall. The initial wall may be enlarged by a fixed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open Displacement


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {X : Observable} {K : Set (Point 2)} {u : Test}

/-- The initial estimate in the local free cube is uniform under enlarging
that cube. The infinite-volume integrability is used for mirror pairings. -/
structure Reading (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r : ℕ) (X : Observable) (B : ℝ) : Prop where
  box : InBox ν r X
  invariant : Invariant X
  free : ∀ s, r ≤ s → Integrable X (freeCube s).toMeasure ∧
    (∫ σ, |X σ| ∂(freeCube s).toMeasure) ≤ B

theorem Reading.prediction_bound {r s : ℕ} {B : ℝ}
    (h : Reading ν r X B) (hs : 0 < s) (hr : r ≤ s) : prediction X s ≤ B :=
  (prediction_le_integral hs h.box.measurable (h.free s hr).1).trans (h.free s hr).2

/-- Inversion oddness of the homogeneous quadratic response. -/
def Odd (r : ℕ) (X : Observable) (B : ℝ) : Prop :=
  (∀ σ, X (σ ∘ Neg.neg) = -X σ) ∧ MemLp X 6 (freeCube (2*r)).toMeasure ∧
    (eLpNorm X 6 (freeCube (2*r)).toMeasure).toReal ≤ B

/-- The remainder is centered for each fixed measurement design. -/
def Centered (ν : ProbabilityMeasure (SpinConfiguration 2))
    (_ : ℕ) (X : Observable) (_ : ℝ) : Prop := (∫ σ, X σ ∂ν.toMeasure) = 0

/-- The prediction for a reading tested on a distant wall gains a
positive power of the ratio of radii. -/
def WallGain (ν : ProbabilityMeasure (SpinConfiguration 2))
    (d : ℝ) (P : ℕ → Observable → ℝ → Prop) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop, ∀ X B,
    0 ≤ B → Reading ν r X B → P r X B → ∀ L : ℕ, k*r ≤ L →
      prediction X L ≤ C * ((r : ℝ) / L) ^ d * B

variable {d C : ℝ} {P : ℕ → Observable → ℝ → Prop}

theorem wall_gain (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Shell.Detects ν) (hd : 0 ≤ d) (hC : 0 < C)
    (hm : ∃ b : ℕ, ∀ᶠ r in atTop, ∀ X B, 0 ≤ B → Reading ν r X B → P r X B →
      ∀ s : ℕ, b*r ≤ s → Shell.mirror ν X s ≤ C * ((r : ℝ) / s) ^ d * B) :
    WallGain ν d P := by
  obtain ⟨F, hF, hf⟩ := hs.transfersL2 hν (predictionComparison ht) hd
  obtain ⟨b, hb⟩ := hm
  let k := b + 1
  have hk : 1 ≤ k := by unfold k; omega
  have hk' : 0 < (k : ℝ) := by positivity
  have hlarge : Tendsto (fun r : ℕ => k * r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r hk) tendsto_id
  refine ⟨2*k, by omega, F * ((k : ℝ) ^ d + C), by positivity, ?_⟩
  filter_upwards [hb, hlarge.eventually hf, eventually_gt_atTop 0] with r hm' hf' hr
  intro X B hB hX hP L hL
  rw [mul_assoc] at hL
  have hr' : r ≤ k*r := Nat.le_mul_of_pos_left _ hk
  have hp : 0 < k*r := hr.trans_le hr'
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hd' := hX.box.enlarge hr'
  have hu (s : ℕ) (h₁ : 2 * (k*r) ≤ s) (_ : s ≤ L) :
      (s : ℝ) ^ d * Shell.mirror ν X s ≤ C * (r : ℝ) ^ d * B := by
    have hs' : b*r ≤ s := (Nat.mul_le_mul_right r (show b ≤ k by omega)).trans (by omega)
    have hs₀ : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    refine (mul_le_mul_of_nonneg_left (hm' X B hB hX hP s hs')
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
    rw [Real.div_rpow (Nat.cast_nonneg _) hs₀.le]
    have hp' := Real.rpow_pos_of_pos hs₀ d
    field_simp

  have hu' := hf' L hL X hd'.measurable hd'.memLp hd'.dependsOn _ (by positivity) hu
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hl d)
  refine hu'.trans ((mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (hX.prediction_bound hp hr') (by positivity)) _) hF.le).trans_eq ?_)
  rw [Nat.cast_mul, Real.mul_rpow hk'.le (Nat.cast_nonneg _),
    Real.div_rpow (Nat.cast_nonneg _) hl.le]
  have hln := Real.rpow_pos_of_pos hl d
  field_simp

theorem odd_wall_gain (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Shell.Detects ν) (ho : OddGain ν d C) (hd : 0 < d) (hC : 0 < C) :
    WallGain ν (2+d) Odd := by
  obtain ⟨k, hk⟩ := ho
  refine wall_gain hν ht hs (by positivity) hC ⟨k, ?_⟩
  filter_upwards [hk] with r hr X B _ hX hP s hs'
  exact (hr X hX.box hX.invariant hP.1 hP.2.1 s hs').trans
    (mul_le_mul_of_nonneg_left hP.2.2 (by positivity))

theorem even_wall_gain (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Shell.Detects ν) (he : EvenGain ν d C) (hd : 0 < d) (hC : 0 < C) :
    WallGain ν (1+d) (Centered ν) := by
  obtain ⟨k, hk⟩ := he
  refine wall_gain hν ht hs (by positivity) hC ⟨k, ?_⟩
  filter_upwards [hk, eventually_gt_atTop 0] with r hr hr' X B _ hX hP s hs'
  exact (hr X hX.box hX.invariant hP s hs').trans
    (mul_le_mul_of_nonneg_left (hX.prediction_bound hr' le_rfl) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local
end
