module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Finite
import Mathlib.Tactic.Ring

/-! # Moving tensor supports with arbitrary ray lengths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

open Stress.Fixed (prediction prediction_nonneg)
open Prediction (turn turn_support turn_bounded turn_prediction turn_integral)
open Stress.Fixed.Construction.Mesh.Grid (centered)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

/-- Gap of an entry before translating its lower support face. -/
def depth (T : Stencil) (k : ℕ) : ℕ :=
  ((k:ℤ) - T.base).toNat

theorem depth_lower (T : Stencil) {r : ℕ} (hb : T.base ≤ r) (hk : 2*r ≤ k) :
    k ≤ 2 * depth T k := by unfold depth; omega

theorem entry_size (hν : IsFreeBoundaryState betaChi ν)
    (T : Stencil) (i : Fin 3) (hk : T.base ≤ k) :
    size ν k (entry T i) = size ν (depth T k) (T.value i 1) := by
  have hm := (T.value i 1).continuous.memLp_of_hasCompactSupport
    (μ := ν.toMeasure) (p := 2) (.of_compactSpace _)
  rw [size,size,cross_self,cross_self,entry]
  apply congrArg Real.sqrt
  apply shift_level hν hm
  rw [align_time]
  unfold depth
  omega

def charge (T : Stencil) (R r n : ℕ) (i : Fin 3) : ℝ :=
  (R:ℝ) / stride n * (((r:ℝ) / depth T (gap (stride n))) ^ (1/2:ℝ) *
    prediction (T.value i 1) r)

variable {T : ℕ → Stencil} {R r : ℕ → ℕ}

/-- Only the unintegrated tensor needs the small supporting box. -/
theorem entry_limit (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ᶠ n in atTop, 1 ≤ r n ∧ 18 * r n ≤ gap (stride n) ∧
      (T n).base ≤ r n ∧ (T n).region ⊆ box (r n))
    {i : Fin 3} (hc : Tendsto (fun n => charge (T n) (R n) (r n) n i) atTop (𝓝 0)) :
    Tendsto (fun n => size ν (gap (stride n)) (weighted (T n) (R n) (stride n) i))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hd⟩ := decay hν
  have hu := hc.const_mul C
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => size_nonneg ..) ?_
  filter_upwards [hs] with n hn
  obtain ⟨hr,hg,hb,hR⟩ := hn
  have hl := depth_lower (T n) hb (show 2 * r n ≤ gap (stride n) by omega)
  have hf := hd (r n) (depth (T n) (gap (stride n))) hr (by omega)
    ((T n).value i 1) (.of_continuous ((T n).value i 1).continuous)
    (((T n).depends i 1).mono (Finset.coe_subset.mpr hR))
  have hn' : 0 ≤ (R n:ℝ) / stride n := by positivity
  rw [weighted,Pi.smul_apply,size_smul,abs_of_nonneg hn',entry_size hν _ _ (by omega)]
  refine (mul_le_mul_of_nonneg_left hf hn').trans ?_
  exact le_of_eq (by unfold charge; ring)

theorem heat_vanishes (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ᶠ n in atTop, 1 ≤ r n ∧ 18 * r n ≤ gap (stride n) ∧
      (T n).base ≤ r n ∧ (T n).region ⊆ box (r n))
    (hc : ∀ i, Tendsto (fun n => charge (T n) (R n) (r n) n i) atTop (𝓝 0)) :
    Tendsto (Mirror.reading (mirrors T R ν)) atTop (𝓝 0) := by
  apply entry_vanishes hν
  intro i ε hε
  refine ⟨∅,1,by simp,zero_lt_one,?_⟩
  filter_upwards [(entry_limit hν hs (hc i)).eventually_le_const hε] with n hn
  exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,by simp,by simp,by simp,by simpa [combination]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
