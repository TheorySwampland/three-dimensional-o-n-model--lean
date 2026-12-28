module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticWeight

/-! Small displacements of one point preserve its distinction from a fixed
finite list of other magnetic points. The magnification may be chosen
inversely proportional to the small scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open Insertion.Wick Geometry

variable {n : ℕ} {y : Config 2 n} {u v : Point 2} {i : Fin n}

theorem away_eventually (hy : Function.Injective (Fin.cons 0 y)) (u : Point 2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s • u ∉ Set.range y := by
  have hn := (Fin.cons_injective_iff.mp hy).1
  have ht : Tendsto (fun s : ℝ => s • u) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun s : ℝ => s • u) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  exact ht.eventually ((Set.finite_range y).isClosed.isOpen_compl.eventually_mem hn)

theorem triple_eventually (hy : Function.Injective (Fin.cons 0 y))
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Function.Injective
      (Fin.cons (s • u) (Fin.cons (s • v) (Fin.cons 0 y))) := by
  filter_upwards [self_mem_nhdsWithin, away_eventually hy u, away_eventually hy v]
    with s hs ha hb
  have hs' := ne_of_gt hs
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_, hy⟩⟩
  · rintro ⟨k, hk⟩
    cases k using Fin.cases with
    | zero => exact huv (smul_right_injective _ hs' hk.symm)
    | succ k =>
      cases k using Fin.cases with
      | zero => exact smul_ne_zero hs' hu hk.symm
      | succ k => exact ha ⟨k, hk⟩
  rintro ⟨k, hk⟩
  cases k using Fin.cases with
  | zero => exact smul_ne_zero hs' hv hk.symm
  | succ k => exact hb ⟨k, hk⟩

theorem nearest_eventually (hy : Function.Injective y) (i : Fin n) (u : Point 2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Nearest (y i + s • u) y i := by
  have hd (j : Fin n) : ∀ᶠ s in 𝓝 (0:ℝ),
      radius (y i - (y i + s • u)) ≤ radius (y j - (y i + s • u)) := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ => le_of_eq (by rw [h])
    have ha (a : Fin n) : Continuous (fun s : ℝ => radius (y a - (y i + s • u))) :=
      continuous_radius.comp (by fun_prop)
    have hp : radius (y i - (y i + (0:ℝ) • u)) < radius (y j - (y i + (0:ℝ) • u)) := by
      rw [zero_smul, add_zero, sub_self]
      simpa [show radius 0 = 0 by simp [radius]] using radius_pos (sub_ne_zero.mpr (hy.ne (Ne.symm h)))
    exact ((ha i).continuousAt.eventually_lt (ha j).continuousAt hp).mono fun _ he => he.le
  exact (eventually_all.mpr hd).filter_mono nhdsWithin_le_nhds

theorem separation_eventually (hy : Function.Injective y) (i : Fin n)
    {R : ℝ} (hR : 0 < R) (hu : 2 ≤ R * radius u) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 1 ≤ R/s ∧ Nearest (y i + s • u) y i ∧
      ∀ j, 2 ≤ R/s * radius (y j - (y i + s • u)) := by
  filter_upwards [self_mem_nhdsWithin, nearest_eventually hy i u,
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with s hs ha h
  change 0 < s at hs
  refine ⟨(one_le_div hs).mpr h.le, ha, fun j => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha j) (by positivity))
  rw [← Geometry.radius_neg, neg_sub, add_sub_cancel_left, radius_smul hs.le,
    ← mul_assoc, div_mul_cancel₀ _ hs.ne']
  exact hu

theorem centered_separation (hy : Function.Injective (Fin.cons 0 y))
    {R : ℝ} (hR : 0 < R) (hu : 2 ≤ R * radius u) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 1 ≤ R/s ∧ Nearest (s • u) (Fin.cons 0 y) 0 ∧
      ∀ j, 2 ≤ R/s * radius (Fin.cons (0 : Point 2) y j - s • u) := by
  simpa only [Fin.cons_zero, zero_add] using separation_eventually hy 0 hR hu

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
