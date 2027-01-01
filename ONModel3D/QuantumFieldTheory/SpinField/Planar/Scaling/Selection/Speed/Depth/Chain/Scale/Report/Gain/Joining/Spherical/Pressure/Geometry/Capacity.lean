module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Labels
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At fixed block ratio and per-atom cost, the local activity
radius ensuring both contact tests is independent of depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


variable {B C D R : ℝ}

structure Capacity (n b : ℕ) (A B C D R : ℝ) : Prop where
  positive : 0 ≤ R
  lower : 0 ≤ D
  upper : 2*D ≤ 1
  child : (b:ℝ)^3 * (R * (C+4*B)) ≤ D
  bound : ∀ x : Cell n, (zone A x).card * (2*D) ≤ 1

theorem available (b : ℕ) (A R : ℝ) (hR : 0 ≤ R) :
    ∃ ε > (0:ℝ), ∀ n > 0, ∀ B C : ℝ, B ≤ ε → C ≤ ε →
      Capacity n b A B C ((b:ℝ)^3*(R*(ε+4*ε))) R := by
  obtain ⟨M,hM⟩ := neighborhood A
  let K := (b:ℝ)^3 * R * 5
  have hk : 0 ≤ K := by unfold K; positivity
  let ε := 1 / (2*(M+1)*(K+1))
  have he : 0 < ε := by unfold ε; positivity
  let D := (b:ℝ)^3*(R*(ε+4*ε))
  have hd : 0 ≤ D := by unfold D; positivity
  have ht : ((M:ℝ)+1) * (2*D) ≤ 1 := by
    calc
      _ = (2*(M+1)*K)*ε := by unfold D K; ring
      _ ≤ (2*(M+1)*(K+1))*ε := by gcongr; linarith
      _ = 1 := mul_one_div_cancel (by positivity)
  refine ⟨ε,he,fun n hn B C hb hc => ⟨hR,hd,?_,?_,?_⟩⟩
  · exact (le_mul_of_one_le_left (by positivity : 0 ≤ 2*D)
      (le_add_of_nonneg_left (Nat.cast_nonneg M))).trans ht
  · gcongr
  intro x
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hM _ hn x)).trans
    (le_add_of_nonneg_right zero_le_one)) (by positivity : 0 ≤ 2*D)).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
