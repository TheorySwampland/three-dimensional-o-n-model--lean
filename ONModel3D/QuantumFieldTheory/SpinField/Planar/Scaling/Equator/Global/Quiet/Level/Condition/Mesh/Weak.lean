module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cluster
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a sufficiently small fixed fraction of a magnetic length
the energy of a weak block is at most one. Its enlarged box fits in
any admissible gap, and its packing ratio is at most linear in the
inverse magnetic length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Thermal.Reheat (distance distance_limit distance_top)
open Block (energy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ τ κ A : ℝ} {a : ℕ → Spacing}

private theorem small_radius (hΔ : Δ < 3/2) (A U : ℝ) :
    ∃ s : ℝ, 0 < s ∧ 8 * (A*(U*(80*s)^(3-Δ)))^2 ≤ 1 := by
  let F := fun s : ℝ => 8 * (A*(U*(80*s)^(3-Δ)))^2
  have hd : 0 < 3-Δ := by linarith
  have hc : Continuous F := continuous_const.mul ((continuous_const.mul (continuous_const.mul
    ((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr hd.le))).pow 2)
  have h : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s,hs,hf⟩ := (Filter.Eventually.and
    (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin)
    (h.eventually_lt_const (show F 0 < 1 by simp [F,Real.zero_rpow hd.ne']))).exists
  exact ⟨s,hs,hf.le⟩

theorem weak (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hs : Scales Q Δ) (c : Spacing) (hτ : τ < 1) (hκ : 0 < κ) (hA : 0 ≤ A) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, M^(-τ) ≤ b →
      ∀ᶠ j in atTop, ∃ R : ℕ, 2 ≤ R ∧ R ≤ distance (a j) κ ∧
        (distance (a j) κ : ℝ)/R ≤ D*M ∧ (a j).val * (80*(R:ℝ)) < b ∧
        energy ν (A*M^(3-Δ)*dose z (a j)) (80*R) ≤ 1 := by
  intro z
  have hΔ := (Sphere.calibrate hν hS hp ⟨a,ha,hl⟩ hs).1
  obtain ⟨_,U,_,hu,h⟩ := units hν hS hp ha hl hs c
  obtain ⟨s,hs₀,hsmall⟩ := small_radius hΔ.2 A U
  let D := 2*κ/s
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (s/κ),
    (tendsto_rpow_atTop (sub_pos.mpr hτ)).eventually_gt_atTop (80*s)] with M hM hm hg b hb
  have hr : 0 < s/M := by positivity
  have hr' : s/M < κ := (div_lt_iff₀' hM).mpr ((div_lt_iff₀ hκ).mp hm)
  have hb' : 80*(s/M) < b := by
    rw [show 1-τ = 1 + -τ by ring,Real.rpow_add hM,Real.rpow_one] at hg
    rw [← mul_div_assoc,div_lt_iff₀' hM]
    exact hg.trans_le (mul_le_mul_of_nonneg_left hb hM.le)
  have hh : κ < D*M*(s/M) := by
    rw [show D*M*(s/M) = 2*κ by unfold D; field_simp]
    linarith
  let R := fun j => distance (a j) (s/M)
  have ht := distance_top ha hr
  have h₁ := distance_limit ha hr
  have h₂ := distance_limit ha hκ
  have h₃ : Tendsto (fun j => 80*R j) atTop atTop :=
    tendsto_atTop_mono (fun j => by unfold R; omega) ht
  have h₄ : Tendsto (fun j => (a j).val * ((80*R j : ℕ):ℝ)) atTop (𝓝 (80*(s/M))) := by
    refine (h₁.const_mul 80).congr ?_
    intro j
    unfold R
    push_cast
    ring
  filter_upwards [ht.eventually_ge_atTop 2,h₁.eventually_lt h₂ hr',
    h₂.eventually_lt (h₁.const_mul (D*M)) hh,h₄.eventually_lt_const hb',
    h h₃ (by positivity) h₄] with j hj hle hratio hgap hunit
  have hrj : 2 ≤ R j := hj
  have hr₀ : 0 < (R j:ℝ) := Nat.cast_pos.mpr (by omega)
  have haj : 0 < (a j).val := (a j).property
  refine ⟨R j,hj,Nat.cast_le (α := ℝ) |>.mp
    (le_of_mul_le_mul_left hle.le haj),(div_le_iff₀ hr₀).mpr ?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ haj
    rw [mul_left_comm]
    exact hratio.le
  · push_cast at hgap
    exact hgap
  have he := budget hν hΔ.1.le (le_refl (1:ℝ)) (show 0 ≤ A*M^(3-Δ) by positivity)
    (show 1 ≤ 80*R j by omega) hunit.2
  rw [Real.one_rpow,mul_one,one_pow,mul_one] at he
  refine he.trans (le_trans (le_of_eq ?_) hsmall)
  rw [show A*M^(3-Δ)*(U*(80*(s/M))^(3-Δ)) = A*(U*(M^(3-Δ)*(80*(s/M))^(3-Δ))) by ring,
    ← Real.mul_rpow hM.le (by positivity),show M * (80*(s/M)) = 80*s by field_simp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
