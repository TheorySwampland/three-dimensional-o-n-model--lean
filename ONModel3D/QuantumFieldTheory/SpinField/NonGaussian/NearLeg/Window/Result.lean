module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.First

/-! Hold the far endpoint fixed during the volume limit. The first
moment therefore loses only the m-th root of the factor Z from the
one remote ordinary leg. The normalization H can be a whole shell
upper bound for the magnetic two-point function. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Bridge.Arm
open Qualification (amplitude amplitude_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos free_at_chi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ} {ρ : ℝ}

theorem first_bound (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (hm : Odd m) (hg : 3 < (3-ρ) * (m:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {i : ℕ} {S : Finset Site} {b : Site} {H Z : ℝ},
      S ⊆ box (2^i) → 0 < H → twoPoint ν b ≤ H → 1 ≤ Z →
      Input ν ρ i b S (Z*H) →
      ∑ x ∈ S, visitMoment ν x b ≤
        K * Z^(1/(m:ℝ)) * ((2:ℝ)^i)^3 * width ν ρ i * H := by
  obtain ⟨L,C,s⟩ := exists_scale hg
  obtain ⟨A,hA,ha⟩ := separated_charge hν hρ m 1
  let B := max A (1 / (amplitude ν 1)^m)
  have hb : 0 < B := hA.trans_le (le_max_left _ _)
  have hc := s.pos
  refine ⟨2 * (1 + C * (L:ℝ)^((3-ρ)*m)) * B^(1/(m:ℝ)),by positivity,?_⟩
  intro i S b H Z hs hh hb' hz hi
  have ht : 0 < Z := zero_lt_one.trans_le hz
  have hp := budget_pos hν ρ i
  have hw := width_pos hν ρ i
  have h₁ : 1 ≤ B * Z * budget ν ρ i ^ m := by
    have hu := amplitude_pos hν 1
    refine le_trans ((div_le_iff₀ (pow_pos hu m)).mp
      (show 1 / amplitude ν 1 ^ m ≤ B from le_max_right _ _)) ?_
    exact mul_le_mul (le_mul_of_one_le_right hb.le hz)
      (pow_le_pow_left₀ hu.le (budget_floor ν ρ i) _) (by positivity) (by positivity)
  have hv : Tendsto (fun n => XY.freeLaw betaChi (box n)) atTop (𝓝 ν) := by
    rw [free_unique hν free_at_chi]
    exact XY.tendsto_freeLaw betaChi_pos.le eventually_subset_box
  refine le_of_tendsto (tendsto_finsetSum S fun x _ =>
    ((continuous_visitMoment x b).tendsto _).comp hv) ?_
  filter_upwards [eventually_subset_box (insert 0 (insert b S))] with n hn
  have ho : (0:Site) ∈ box n := hn (by simp)
  have hy : b ∈ box n := hn (by simp)
  have hS : S ⊆ box n := fun _ hx => hn (by simp [hx])
  have hcast : (↑(2^i:ℕ):ℝ) = (2:ℝ)^i := by push_cast; rfl
  have h₂ : 1 ≤ B * Z * (((↑(2^i:ℕ):ℝ)^ρ * width ν ρ i)^m) := by
    rw [hcast]; exact h₁
  have hx := s.finite_first hν ⟨0,ho⟩ ⟨b,hy⟩ rfl hS (by positivity) hs hm hh hw
    (mul_pos hb ht) h₂ hb' (by
      intro l hl hu X Y hX hY hS' hD
      have hu' := ha hi l hl (by simpa using hu) X Y hX hY hS' hD
      refine hu'.trans ?_
      rw [hcast]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show A ≤ B from le_max_left _ _) (pow_nonneg hp.le m))
          (show 0 ≤ ((l:ℝ)^(-ρ))^m by positivity)) (mul_nonneg ht.le hh.le)).trans_eq ?_
      unfold budget
      ring)
  refine hx.trans_eq ?_
  rw [Real.mul_rpow hb.le ht.le,hcast]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
