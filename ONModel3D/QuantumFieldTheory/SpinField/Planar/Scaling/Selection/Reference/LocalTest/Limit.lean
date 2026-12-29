module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Window

/-! Recover the actual single-site conditional by increasingly large punctured cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Submodule
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S T : Finset Site} {i : Site}

def puncture (i : Site) (n : ℕ) := (cubes.box n).erase i

theorem puncture_mono (i : Site) {m n : ℕ} (h : m ≤ n) : puncture i m ⊆ puncture i n :=
  erase_subset_erase i (cubes.increase h)

theorem puncture_sup (q : Letters A) (i : Site) :
    (⨆ n, window q (puncture i n)).topologicalClosure = (residual q i)ᗮ := by
  rw [← orthogonal_orthogonal_eq_closure]
  suffices he : (⨆ n, window q (puncture i n))ᗮ = residual q i by rw [he]
  refine le_antisymm ?_ ?_
  · intro f hf S hs x
    obtain ⟨n,hn⟩ := cubes.cover S
    have hu : S ⊆ puncture i n := subset_erase.mpr ⟨hn,hs⟩
    exact hf _ (le_iSup (fun j => window q (puncture i j)) n
      (window_mono hu (window_word S x)))
  rw [← iInf_orthogonal]
  exact le_iInf fun n f hf =>
    (orthogonal_window q _ f).mpr (hf _ (notMem_erase i (cubes.box n)))

open Meet.Reading.Orbit (source)

variable [Nonempty A] {b : ℕ} {K : Channel b A} (hk : K.push q = q)

/-- A single missing site is permitted even as the observation boxes
grow to the entire lattice. -/
theorem puncture_limit (i : Site) (f : Hilbert q) :
    Tendsto (fun n => (source hk).localize (puncture i n) f) atTop (𝓝 (condition q i f)) := by
  have h := starProjection_tendsto_closure_iSup (fun n => window q (puncture i n))
    (fun _ _ hm => window_mono (puncture_mono i hm)) f
  simp_rw [window_apply hk] at h
  simpa only [condition,puncture_sup] using h

theorem puncture_bound (i : Site) (n : ℕ) (f : Hilbert q) :
    ‖condition q i f - (source hk).localize (cubes.box n) (condition q i f)‖ ≤
      ‖condition q i f - (source hk).localize (puncture i n) f‖ := by
  let g := (source hk).localize (puncture i n) f
  have h : (source hk).projection (cubes.box n) g = g := by
    rw [← Sample.localize_apply]
    exact (source hk).localize_large (erase_subset i (cubes.box n)) f
  have hb : ‖condition q i f - (source hk).projection (cubes.box n) (condition q i f)‖ ≤
      ‖condition q i f - (source hk).projection (cubes.box n) g‖ :=
    (source hk).best (cubes.box n) (fun x => (source hk).average (cubes.box n) x g) _
  rw [h] at hb
  rw [Sample.localize_apply]
  exact hb

theorem condition_converge (i : Site) (f : Hilbert q) :
    Tendsto (fun n => (source hk).localize (cubes.box n) (condition q i f)) atTop
      (𝓝 (condition q i f)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => ?_) (tendsto_iff_dist_tendsto_zero.mp (puncture_limit hk i f)))
  rw [dist_comm,dist_eq_norm,dist_comm,dist_eq_norm]
  exact puncture_bound hk i n f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
