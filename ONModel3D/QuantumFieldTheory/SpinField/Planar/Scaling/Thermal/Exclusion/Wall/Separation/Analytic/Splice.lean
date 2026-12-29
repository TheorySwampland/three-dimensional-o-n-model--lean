module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Change

/-! Replace all centers one at a time. The number of labels is
fixed at this stage. No joint estimate in the word length or the
accuracy of the outer limiting procedure is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι κ : Type*} {l : Filter ι} {f : Filter κ} {N : ι → ℕ} {a : κ → ℝ} {r : ℝ}
    {m : ℕ} {W : ι → Stress.Fixed.Observable} {X : ι → Fin m → Stress.Fixed.Observable}
    {x y : κ × ι → Fin m → Site}

theorem change (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hX : ∀ k, Priced l N (fun i => X i k))
    (hc : ∀ᶠ z in f.curry l, Clear (N z.2) r (W z.2) (x z))
    (hs : Tendsto a f (𝓝 0)) (ha : ∀ᶠ j in f, 0 < a j)
    (hy : ∀ᶠ z in f.curry l, ∀ k, y z k - x z k ∈ QFTModel.ONModel3D.box ⌊a z.1*N z.2⌋₊) :
    Tendsto (fun z => value (W z.2) (y z) (X z.2) - value (W z.2) (x z) (X z.2))
      (f.curry l) (𝓝 0) := by
  let splice (S : Finset (Fin m)) (z : κ × ι) (k : Fin m) :=
    if k ∈ S then y z k else x z k
  have ho : Tendsto Prod.fst (f.curry l) f := tendsto_fst.mono_left curry_le_prod
  have hnear (S : Finset (Fin m)) :
      ∀ᶠ z in f.curry l, ∀ k, dist (splice S z k) (x z k) ≤ r*N z.2 := by
    filter_upwards [hy,ho.eventually (hs.eventually_le_const hr),ho.eventually ha]
      with z hz hu hv k
    unfold splice
    split
    · rw [dist_eq_norm]
      exact (Critical.mem_box_norm.mp (hz k)).trans
        ((Nat.floor_le (mul_nonneg hv.le (Nat.cast_nonneg _))).trans
          (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)))
    rw [dist_self]
    positivity
  have hu (S : Finset (Fin m)) :
      Tendsto (fun z => value (W z.2) (splice S z) (X z.2) - value (W z.2) (x z) (X z.2))
        (f.curry l) (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty =>
      have he (z) : splice ∅ z = x z := by funext k; simp [splice]
      simp only [he,sub_self]
      exact tendsto_const_nhds
    | @insert i S hi ih =>
      have he (z) : Function.update (splice S z) i (splice S z i + (y z i-x z i)) =
          splice (insert i S) z := by
        funext k
        by_cases hk : k = i
        · subst k
          simp [splice,hi]
        simp [splice,hk]
      have ht' := change_one ht hn hw hr hr' hX hc (hnear S) hs ha
        (u := fun z => y z i - x z i) (hy.mono fun _ h => h i) i
      have hsum := ht'.add ih
      rw [add_zero] at hsum
      exact hsum.congr fun z => by rw [he,sub_add_sub_cancel]
  have he (z) : splice Finset.univ z = y z := by funext k; simp [splice]
  simpa only [he] using hu Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
