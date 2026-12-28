module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Orbit
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! The remaining forward mass of a lower semicontinuous extended
deficit. It suffices that this mass is finite separately on each orbit.
Fatou's lemma applies in the topology of the cluster set itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

variable {X : Type*} {K : Set X} {S : ℝ → X → X} {φ : X → ℝ≥0∞}

def remaining (S : ℝ → X → X) (φ : X → ℝ≥0∞) (P : X) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (0 : ℝ), φ (S u P)

def potential (S : ℝ → X → X) (φ : X → ℝ≥0∞) (P : X) : ℝ :=
  -(Real.pi * (remaining S φ P).toReal)

/-- Translation turns every tail into a forward integral at another
point of the same complete orbit. -/
theorem translate {P : X} (ha : ∀ t u, S (t + u) P = S t (S u P))
    (hm : Measurable (fun u => φ (S u P))) (t : ℝ) :
    remaining S φ (S t P) = ∫⁻ u in Ioi t, φ (S u P) := by
  conv_rhs => rw [← map_add_right_eq_self volume t,
    setLIntegral_map (g := fun x : ℝ => x + t) measurableSet_Ioi hm (by fun_prop)]
  have he : (· + t) ⁻¹' Ioi t = Ioi (0 : ℝ) := by ext u; simp
  simp only [remaining, he, ha]

variable [TopologicalSpace X]

theorem lower_orbit (hi : ∀ P ∈ K, ∀ t, S t P ∈ K)
    (hc : ∀ P ∈ K, Continuous (fun t => S t P)) (hl : LowerSemicontinuousOn φ K)
    {P : X} (hP : P ∈ K) : LowerSemicontinuous (fun t => φ (S t P)) :=
  lowerSemicontinuousOn_univ_iff.mp <| hl.comp (hc P hP).continuousOn
    (fun t _ => hi P hP t)

variable [FirstCountableTopology ↥K]

theorem lower_remaining (hi : ∀ P ∈ K, ∀ t, S t P ∈ K)
    (hc : ∀ P ∈ K, Continuous (fun t => S t P)) (hs : ∀ t, ContinuousOn (S t) K)
    (hl : LowerSemicontinuousOn φ K) : LowerSemicontinuousOn (remaining S φ) K := by
  apply lowerSemicontinuous_restrict_iff.mp
  intro P
  change LowerSemicontinuousAt (K.domRestrict (remaining S φ)) P
  rw [lowerSemicontinuousAt_iff_le_liminf]
  let f (Q : K) (t : ℝ) := φ (S t Q.val)
  have hm (Q : K) : Measurable (f Q) := (lower_orbit hi hc hl Q.property).measurable
  refine le_trans ?_ (lintegral_liminf_le (μ := volume.restrict (Ioi 0)) (u := 𝓝 P) hm)
  apply lintegral_mono
  intro t
  have hv : LowerSemicontinuousOn (fun Q => φ (S t Q)) K :=
    hl.comp (hs t) (fun Q hQ => hi Q hQ t)
  exact lowerSemicontinuousAt_iff_le_liminf.mp (lowerSemicontinuous_restrict_iff.mpr hv P)

theorem upper_potential (hi : ∀ P ∈ K, ∀ t, S t P ∈ K)
    (hc : ∀ P ∈ K, Continuous (fun t => S t P)) (hs : ∀ t, ContinuousOn (S t) K)
    (hl : LowerSemicontinuousOn φ K) (hf : ∀ P ∈ K, remaining S φ P ≠ ∞) :
    UpperSemicontinuousOn (potential S φ) K := by
  intro P hP b hb
  unfold potential at hb ⊢
  by_cases hz : 0 < b
  · exact .of_forall fun _ => lt_of_le_of_lt
      (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le ENNReal.toReal_nonneg)) hz
  have hn := div_nonneg (neg_nonneg.mpr (le_of_not_gt hz)) Real.pi_pos.le
  have h₁ : ENNReal.ofReal (-b / Real.pi) < remaining S φ P := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal hn (hf P hP), div_lt_iff₀ Real.pi_pos]
    linarith only [hb]
  filter_upwards [lower_remaining hi hc hs hl P hP _ h₁, self_mem_nhdsWithin] with Q h₂ hQ
  change ENNReal.ofReal (-b / Real.pi) < remaining S φ Q at h₂
  rw [ENNReal.ofReal_lt_iff_lt_toReal hn (hf Q hQ), div_lt_iff₀ Real.pi_pos] at h₂
  linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total
end
