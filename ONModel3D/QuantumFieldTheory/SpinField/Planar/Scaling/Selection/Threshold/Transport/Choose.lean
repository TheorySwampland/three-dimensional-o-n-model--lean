module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Window
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Finite lists give coherent choices on a single filter of moving
frames. Two different tolerances can therefore be compared against
the same orthonormal vector, even when their lists are disjoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

open Filter Metric Set
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {F : X → Fiber} {p : X} {k : ℕ}
    {w : ∀ q : X, I → (F q).E}

private theorem gram_error {P : Fiber} {v : Fin k → P.E} (ho : Orthonormal ℝ v)
    {ε : ℝ} (he : ε ≤ 1) (i j : Fin k) {u t : P.E}
    (hu : dist u (v i) ≤ ε) (ht : dist t (v j) ≤ ε) :
    |⟪u,t⟫_ℝ - (if i = j then 1 else 0)| ≤ 3 * ε := by
  rw [dist_eq_norm] at hu ht
  have h : ‖t‖ ≤ 2 := by
    have hb := norm_add_le (t-v j) (v j)
    rw [sub_add_cancel,ho.1 j] at hb
    linarith only [hb,ht,he]
  have hp : 0 ≤ ε := (norm_nonneg _).trans ht
  have h₁ := (abs_real_inner_le_norm (u-v i) t).trans
    (mul_le_mul hu h (norm_nonneg _) hp)
  have h₂ := abs_real_inner_le_norm (v i) (t-v j)
  rw [inner_sub_left] at h₁
  rw [inner_sub_right,ho.1,one_mul,orthonormal_iff_ite.mp ho] at h₂
  exact (abs_sub_le _ ⟪v i,t⟫_ℝ _).trans ((add_le_add h₁ (h₂.trans ht)).trans_eq (by ring))

theorem Prepared.coherent (h : Prepared F w p k) (hr : Readings F w p)
    (hf : ∃ᶠ q in 𝓝 p, k ≤ (F q).multiplicity)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) (hb : ∀ n, ε n ≤ 1) :
    ∃ v : ℕ → Fin k → (F p).E,
      (∀ n, Errors (F p) (v n) (3 * ε n)) ∧
      ∀ i n m, dist (v n i) (v m i) ≤ ε n + ε m := by
  let Y := {q : X // k ≤ (F q).multiplicity}
  let u : Y → X := Subtype.val
  have : (comap u (𝓝 p)).NeBot :=
    comap_neBot_iff_frequently.mpr (hf.mono fun q hq => ⟨⟨q,hq⟩,rfl⟩)
  let V := Ultrafilter.of (comap u (𝓝 p))
  have hu : Tendsto u (V : Filter Y) (𝓝 p) :=
    tendsto_comap.mono_left (Ultrafilter.of_le _)
  choose x hx ho using fun q : Y => (F (u q)).exists_frame (k := k) q.property
  have hp (n : ℕ) (i : Fin k) :
      ∃ a : I, ∀ᶠ q in (V : Filter Y),
        dist (w (u q) a) (x q i) ≤ ε n ∧ defect (F (u q)) (w (u q) a) ≤ ε n := by
    obtain ⟨s,hs⟩ := h (ε n) (he n)
    let A (a : I) (q : Y) := dist (w (u q) a) (x q i) ≤ ε n ∧
      defect (F (u q)) (w (u q) a) ≤ ε n
    have hA : ∀ᶠ q in (V : Filter Y), ∃ a ∈ (s : Set I), A a q := by
      filter_upwards [hu.eventually hs] with q hq
      exact hq (x q) (hx q) (ho q) i
    obtain ⟨a,_,ha⟩ := (Ultrafilter.eventually_exists_mem_iff (f := V) (P := A)
      s.finite_toSet).mp hA
    exact ⟨a,ha⟩
  choose a ha using hp
  refine ⟨fun n i => w p (a n i),fun n => ⟨?_,?_,?_⟩,?_⟩
  · intro i j
    refine le_of_tendsto ((((hr.gram (a n i) (a n j)).tendsto.comp hu).sub_const _).abs) ?_
    filter_upwards [ha n i,ha n j] with q hi hj
    exact gram_error (P := F (u q)) (ho q) (hb n) i j hi.1 hj.1
  · intro i
    refine (le_of_tendsto ((hr.defect (a n i)).tendsto.comp hu)
      ((ha n i).mono fun _ ht => ht.2)).trans ?_
    exact le_mul_of_one_le_left (he n).le (by norm_num)
  · intro i
    rw [infDist_zero_of_mem (hr.fixed (a n i))]
    exact (mul_pos (by norm_num) (he n)).le
  intro i n m
  refine le_of_tendsto ((hr.distance (a n i) (a m i)).tendsto.comp hu) ?_
  filter_upwards [ha n i,ha m i] with q hn hm
  exact (dist_triangle_right _ _ (x q i)).trans (add_le_add hn.1 hm.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
