module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Bounded representatives for the completed Hilbert ultraproduct -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra

open Filter
open scoped Topology

/-- An escaping natural index lets one choose a bounded section representing
any vector in the completion. -/
theorem vector_surjective {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (U : Ultrafilter ι) {n : ι → ℕ}
    (hn : Tendsto n U atTop) : Function.Surjective (vector U (E := E)) := by
  classical
  intro v
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ (k) : 0 < δ k := by dsimp [δ]; positivity
  have ha : Antitone δ := by
    intro j k hjk
    change 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1)
    exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hjk) le_rfl)
  choose x hx using fun k => (dense_vector U (E := E)).exists_dist_lt v (hδ k)
  have hd (a b : sections E) : Tendsto (fun i => dist (a.val i) (b.val i)) U
      (𝓝 (dist (vector U a) (vector U b))) := by
    simpa only [dist_eq_norm,map_sub,Submodule.coe_sub,Pi.sub_apply] using norm_vector U (a-b)
  let good (i : ι) (m : ℕ) : Prop := ∀ k : Fin (m+1),
    dist ((x m).val i) ((x k).val i) ≤ 3*δ k
  have hgood (m : ℕ) : ∀ᶠ i in U, good i m := by
    refine eventually_all.mpr fun k => ?_
    have hkm : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
    have hlim : dist (vector U (x m)) (vector U (x k)) < 3*δ k := by
      calc
        _ ≤ dist (vector U (x m)) v + dist v (vector U (x k)) := dist_triangle _ _ _
        _ < 3*δ k := by
          rw [dist_comm (vector U (x m)) v]
          linarith only [hx m,hx (k : ℕ),ha hkm,hδ (k : ℕ)]
    exact ((hd (x m) (x k)).eventually_lt_const hlim).mono fun _ h => h.le
  let m (i : ι) := Nat.findGreatest (good i) (n i)
  have hm (i : ι) : good i (m i) := by
    apply Nat.findGreatest_spec (Nat.zero_le (n i))
    intro k
    have hk : (k : ℕ) = 0 := Nat.lt_one_iff.mp k.isLt
    simp only [hk,dist_self]
    exact mul_nonneg (by positivity) (hδ 0).le
  have hlarge (k : ℕ) : ∀ᶠ i in U, k ≤ m i := by
    filter_upwards [hn.eventually (eventually_ge_atTop k),hgood k] with i hki hi
    exact Nat.le_findGreatest hki hi
  obtain ⟨C,hC⟩ := (x 0).property
  let y : sections E := ⟨fun i => (x (m i)).val i,by
    refine ⟨3*δ 0+C,fun i => ?_⟩
    have hi := hm i (⟨0,Nat.zero_lt_succ _⟩ : Fin (m i+1))
    rw [dist_eq_norm] at hi
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hi (hC i))⟩
  have hclose (k : ℕ) : dist (vector U y) v ≤ 4*δ k := by
    have hb : dist (vector U y) (vector U (x k)) ≤ 3*δ k := by
      apply le_of_tendsto (hd y (x k))
      filter_upwards [hlarge k] with i hi
      exact hm i (⟨k,Nat.lt_succ_of_le hi⟩ : Fin (m i+1))
    calc
      _ ≤ dist (vector U y) (vector U (x k)) + dist (vector U (x k)) v := dist_triangle _ _ _
      _ ≤ 4*δ k := by rw [dist_comm (vector U (x k)) v]; linarith only [hb,(hx k).le]
  have hzero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨y,dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
  exact ge_of_tendsto' (by simpa only [mul_zero] using hzero.const_mul 4) hclose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra
