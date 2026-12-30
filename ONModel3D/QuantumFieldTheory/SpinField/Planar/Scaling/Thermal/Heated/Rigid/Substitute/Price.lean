module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Critical

/-! The upper exponent of the thermal unit is strictly below
eleven quarters. This pays an arbitrary fixed number of early
walls, even if the first test is only bounded there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}


variable {R s : ℕ} {a x B : ℝ}

private theorem price
    (hj : 0 < j) (hj' : j ≤ R) (hs : s ≤ 32*j)
    (h : Unit.p ν j ≤ C * ((R:ℝ)/j)^a * Unit.p ν R) :
    (s:ℝ)^(11/4:ℝ) * Unit.p ν j ≤
      ((j:ℝ)/R)^(11/4-a) * (32^(11/4:ℝ)*C) * ((R:ℝ)^(11/4:ℝ) * Unit.p ν R) := by
  have hp : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hR : (0:ℝ) < R := hp.trans_le (Nat.cast_le.mpr hj')
  have hu : (s:ℝ)^(11/4:ℝ) ≤ (32*(j:ℝ))^(11/4:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hs) (by norm_num)
  refine (mul_le_mul hu h (Unit.p_nonneg ..) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hp.le,Real.div_rpow hR.le hp.le,
    Real.div_rpow hp.le hR.le,Real.rpow_sub hp,Real.rpow_sub hR]
  field_simp

theorem slack (b : Base ν S hS p) (hB : 0 < B) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ K : ℕ, 2 ≤ K → ∃ δ > (0:ℝ),
      ∀ r R : ℕ, 0 < r → (r:ℝ) ≤ δ*R →
      ∀ s j : ℕ, r ≤ j → j ≤ R → s ≤ 32*j →
      ∀ x : ℝ, x ≤ B * Unit.p ν j → (K*r ≤ j → x ≤ η * Unit.p ν j) →
        (s:ℝ)^(11/4:ℝ) * x ≤ ε * ((R:ℝ)^(11/4:ℝ) * Unit.p ν R) := by
  obtain ⟨a,C,_,ha',hC,h⟩ := Heated.Insertion.unit_ratio b.free b.nonzero b.recovers
  have hC' := zero_lt_one.trans_le hC
  let D := 32^(11/4:ℝ) * C
  have hD : 0 < D := by unfold D; positivity
  refine ⟨ε/D,by positivity,fun K hK => ?_⟩
  have hp := sub_pos.mpr ha'
  have hlim : Tendsto (fun t : ℝ => t^(11/4-a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).rpow_const (Or.inr hp.le)
    rwa [Real.zero_rpow hp.ne'] at hh
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (hlim.eventually_le_const (by positivity : 0 < ε/(B*D)))).exists
  change 0 < t at ht
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  refine ⟨t/K,by positivity,?_⟩
  intro r R hr hr' s j hj hj' hs x hx hx'
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr (hr.trans_le (hj.trans hj'))
  have hj₀ := hr.trans_le hj
  let Y := (R:ℝ)^(11/4:ℝ) * Unit.p ν R
  have hY : 0 ≤ Y := mul_nonneg (by positivity) (Unit.p_nonneg ..)
  have hcost := price hj₀ hj' hs (h _ _ hj₀ hj')
  have ht₀ (v : ℝ) (hv : 0 < v) (hvx : x ≤ v * Unit.p ν j)
      (hv' : ((j:ℝ)/R)^(11/4-a) * (v*D) ≤ ε) :
      (s:ℝ)^(11/4:ℝ) * x ≤ ε * Y := by
    have he := mul_le_mul_of_nonneg_left hvx (by positivity : 0 ≤ (s:ℝ)^(11/4:ℝ))
    rw [mul_left_comm] at he
    exact he.trans ((mul_le_mul_of_nonneg_left hcost hv.le).trans
      ((le_of_eq (by unfold D Y; ring :
        v * (((j:ℝ)/R)^(11/4-a) * (32^(11/4:ℝ)*C) * ((R:ℝ)^(11/4:ℝ) * Unit.p ν R)) =
          ((j:ℝ)/R)^(11/4-a) * (v*D) * Y)).trans (mul_le_mul_of_nonneg_right hv' hY)))
  by_cases hk : K*r ≤ j
  · refine ht₀ _ (by positivity) (hx' hk) ?_
    rw [div_mul_cancel₀ _ hD.ne']
    exact mul_le_of_le_one_left hε.le (Real.rpow_le_one (by positivity)
      ((div_le_one hR).mpr (Nat.cast_le.mpr hj')) hp.le)
  refine ht₀ B hB hx ((le_div_iff₀ (by positivity)).mp
    ((Real.rpow_le_rpow (by positivity) ?_ hp.le).trans ht'))
  rw [div_le_iff₀ hR]
  refine (show (j:ℝ) ≤ K*(r:ℝ) by exact_mod_cast (le_of_not_ge hk)).trans ?_
  refine (mul_le_mul_of_nonneg_left hr' hK'.le).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
