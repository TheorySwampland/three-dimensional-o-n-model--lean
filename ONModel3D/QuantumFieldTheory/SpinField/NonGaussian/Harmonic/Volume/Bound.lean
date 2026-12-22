module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Estimate

/-! Control the entire sampled magnetic density by an inverse square, including the origin cell and points beyond the reference radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume

open Filter MeasureTheory QFTInfra.Foundation Threshold Spatial
open Long.Profile (Selected)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Charge.Tail (radius)
open NearLeg (cast_radius)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Point 2}
    {i m r R : ℕ} {x : Site} {a C t η : ℝ}

def density (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) (X : Point 2) :=
  twoPoint ν (index i X) / axial ν (2^i)

theorem snap (i : ℕ) (X : Point 2) :
    ‖point i (index i X) - X‖ ≤ unit i :=
  ConstructiveQFT.Model.Ising3D.ScalingLimit.norm_latticePoint_translationSite_sub_le (unit_pos i) X

theorem snap_norm (i : ℕ) (x : Site) : ‖point i x‖ = ‖x‖ / (2:ℝ)^i := by
  rw [div_eq_inv_mul]
  exact Critical.norm_sample_site ⟨_,unit_pos i⟩ x

theorem radius_control (i : ℕ) (hX : X ≠ 0) :
    (2:ℝ)^i / meshRadius (index i X) ≤ 2/‖X‖ := by
  have hn := radius_pos (index i X)
  have hh : ‖X‖ ≤ ‖point i (index i X)‖ + ‖point i (index i X) - X‖ := by
    have hu := norm_sub_le (point i (index i X)) (point i (index i X)-X)
    rwa [sub_sub_cancel] at hu
  rw [snap_norm,← cast_radius] at hh
  have he : (radius (index i X):ℝ) ≤ meshRadius (index i X) :=
    by exact_mod_cast (le_max_right 1 (radius (index i X)))
  rw [div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr hX)]
  have hs := snap i X
  rw [unit,← one_div] at hs
  have h₁ := hh.trans (add_le_add
    (div_le_div_of_nonneg_right he (by positivity)) hs)
  rw [← add_div,le_div_iff₀ (by positivity)] at h₁
  have h₂ : (1:ℝ) ≤ meshRadius (index i X) := by exact_mod_cast hn
  linarith only [h₁,h₂]

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, Selected ν η i →
      ∀ X : Point 2, X ≠ 0 → |density ν i X| ≤ 1 + C / ‖X‖^2 := by
  have hc := pointDecayConstant_pos
  obtain ⟨a,ha,hl⟩ := axial_lower hν
  refine ⟨8*(1+pointDecayConstant)/a,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3] with v hv hr X hx
  have he := hl v hv (hr.weak hη)
  rw [Nat.mul_comm 3,pow_mul] at he
  have ht := axial_pos hν (2^v)
  rw [density,abs_of_nonneg (div_nonneg (twoPoint_nonneg hν _) ht.le)]
  rcases le_or_gt (meshRadius (index v X)) (2^v) with hmm|hmm
  · have hh := near hν (Budget.IsRecord.of_le hr (by linarith only [hη])) ha he hmm
    refine hh.trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (radius_control v hx) 2) (by positivity)).trans_eq (by ring)
  have hs : 2^v ≤ radius (index v X) := by
    unfold meshRadius at hmm
    have : 0 < (2:ℕ)^v := by positivity
    omega
  have hg : (↑(2^v:ℕ):ℝ) ≤ ‖index v X‖ := by rw [← cast_radius]; exact_mod_cast hs
  exact ((div_le_one ht).mpr (twoPoint_le_axial_of_norm hν hg)).trans
    (le_add_of_nonneg_right (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume
end
