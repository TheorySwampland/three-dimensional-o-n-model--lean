module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The constants comparing a source coefficient with a magnetic unit
are uniform in the physical radius. The starting mesh may depend on
the radius. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi boxSum)
open Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {a : ℕ → Spacing}

theorem calibrated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (c : Spacing) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ r : ℕ in atTop,
      L ≤ Report.unit ν r * Report.scale z r ∧ Report.unit ν r * Report.scale z r ≤ U := by
  intro z
  obtain ⟨L,U,hL,hU,h⟩ := Sphere.Barrier.calibration hν hS hp c
  have hg : Tendsto (fun j : ℕ => max j 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left ..) tendsto_id
  refine ⟨1/L,Real.sqrt U,by positivity,by positivity,?_⟩
  filter_upwards [h _ (fun _ => zero_lt_one.trans_le (le_max_right ..)) hg,
    eventually_ge_atTop 1] with r hr hr'
  rw [max_eq_left hr'] at hr
  have hu := Report.unit_pos hν hr'
  have hn : (0:ℝ) < r := Nat.cast_pos.mpr hr'
  have hx := NonGaussian.Threshold.boxSum_pos hν r
  obtain ⟨h₁,h₂⟩ := hr
  constructor
  · rw [← one_div,div_le_iff₀ hu] at h₁
    rw [div_le_iff₀ hL]
    exact h₁.trans_eq (by dsimp [z]; ring)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hU.le,mul_pow,Report.unit,Real.sq_sqrt (by positivity)]
  calc
    _ = (z (mesh r)).val^2 * boxSum ν r / (r:ℝ)^3 := by
      rw [Report.scale,mesh_val hr']
      field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr h₂

theorem units (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hs : Scales Q Δ) (c : Spacing) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ {m : ℕ → ℕ} {r : ℝ}, Tendsto m atTop atTop → 0 < r →
      Tendsto (fun j => (a j).val * m j) atTop (𝓝 r) → ∀ᶠ j in atTop,
      L*r^(3-Δ) ≤ Report.unit ν (m j) * dose z (a j) ∧
        Report.unit ν (m j) * dose z (a j) ≤ U*r^(3-Δ) := by
  intro z
  obtain ⟨L,U,hL,hU,h⟩ := calibrated hν hS hp c
  refine ⟨L/2,U*2,by positivity,by positivity,?_⟩
  intro m r hm hr hR
  have ht := (along hν hS hp ha hl hs c hm hr hR).2
  have hd := Real.rpow_pos_of_pos hr (3-Δ)
  filter_upwards [hm.eventually h,ht.eventually (le_mem_nhds
    (show r^(3-Δ)/2 < r^(3-Δ) by linarith)),ht.eventually (ge_mem_nhds
    (show r^(3-Δ) < 2*r^(3-Δ) by linarith))] with j hj hj₁ hj₂
  have hv : Report.unit ν (m j) * dose z (a j) =
      Report.unit ν (m j) * Report.scale z (m j) * (dose z (a j) / Report.scale z (m j)) := by
    have hp := Report.scale_pos z (m j)
    field_simp
  rw [hv,show L/2 * r^(3-Δ) = L * (r^(3-Δ)/2) by ring,mul_assoc U]
  exact ⟨mul_le_mul hj.1 hj₁ (by positivity) (hL.le.trans hj.1),
    mul_le_mul hj.2 hj₂ ((show 0 ≤ r^(3-Δ)/2 by positivity).trans hj₁) hU.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
end
