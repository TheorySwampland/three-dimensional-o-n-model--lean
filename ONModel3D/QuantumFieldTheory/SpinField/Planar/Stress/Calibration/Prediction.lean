module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-!
# Weighted prediction on a finite interval of radii

The predicate records an upper bound for the finite maximum in the free-box
comparison. All observables being subtracted use the same initial radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- A bound on every term of the envelope from `r` to `n`. -/
structure PredictionBound (ε : ℝ) (r n : ℕ) (X : Observable) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound : ∀ k : ℕ, r ≤ k → k ≤ n →
    ((k : ℝ) / n) ^ ε * ((k : ℝ) ^ 3 * prediction X k) ≤ M

namespace PredictionBound

variable {ε M L : ℝ} {r n m : ℕ} {X Y : Observable}

/-- The starting bound may depend on the finite support and the observable. -/
theorem exists_bound (ε : ℝ) (r n : ℕ) (X : Observable) :
    ∃ M, PredictionBound ε r n X M := by
  let f := fun k : ℕ => ((k : ℝ) / n) ^ ε * ((k : ℝ) ^ 3 * prediction X k)
  have hf (k : ℕ) : 0 ≤ f k := by
    have := prediction_nonneg X k
    unfold f
    positivity
  exact ⟨∑ k ∈ Finset.Icc r n, f k, Finset.sum_nonneg (fun k _ => hf k),
    fun k hr hk => Finset.single_le_sum (f := f) (fun i _ => hf i)
      (Finset.mem_Icc.2 ⟨hr, hk⟩)⟩

theorem mono (h : PredictionBound ε r n X M) (hML : M ≤ L) :
    PredictionBound ε r n X L :=
  ⟨h.nonneg.trans hML, fun k hr hk => (h.bound k hr hk).trans hML⟩

theorem restrict (h : PredictionBound ε r n X M) (hr : r ≤ m) :
    PredictionBound ε m n X M :=
  ⟨h.nonneg, fun k hm hk => h.bound k (hr.trans hm) hk⟩

theorem last (h : PredictionBound ε r n X M) (hr : r ≤ n) (hn : 0 < n) :
    (n : ℝ) ^ 3 * prediction X n ≤ M := by
  simpa only [div_self (show (n : ℝ) ≠ 0 by positivity), Real.one_rpow, one_mul] using
    h.bound n hr le_rfl

theorem smul (h : PredictionBound ε r n X M) (a : ℝ) :
    PredictionBound ε r n (a • X) (|a| * M) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg, fun k hr hk => ?_⟩
  rw [prediction_smul, mul_left_comm ((k : ℝ) ^ 3) |a|, mul_left_comm _ |a|]
  exact mul_le_mul_of_nonneg_left (h.bound k hr hk) (abs_nonneg _)

theorem add (h : PredictionBound ε r n X M) (g : PredictionBound ε r n Y L)
    (hX : Measurable X) (hY : IsBoundedObservable Y) :
    PredictionBound ε r n (X + Y) (M + L) := by
  refine ⟨add_nonneg h.nonneg g.nonneg, fun k hr hk => ?_⟩
  calc
    _ ≤ ((k : ℝ) / n) ^ ε * ((k : ℝ) ^ 3 * (prediction X k + prediction Y k)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (prediction_add_le_of_measurable hX hY k) (by positivity))
        (by positivity)
    _ ≤ M + L := by
      rw [mul_add, mul_add]
      exact add_le_add (h.bound k hr hk) (g.bound k hr hk)

theorem sub_smul (h : PredictionBound ε r n X M) (g : PredictionBound ε r n Y L)
    (hX : Measurable X) (hY : IsBoundedObservable Y) (a : ℝ) :
    PredictionBound ε r n (X - a • Y) (M + |a| * L) := by
  simpa only [sub_eq_add_neg, neg_smul, abs_neg] using
    h.add (g.smul (-a)) hX (hY.smul (-a))

/-- An extension attenuates the old part by `(n/m)^ε`. -/
theorem extend (h : PredictionBound ε r n X M) (hε : 0 ≤ ε)
    (hn : 0 < n) (hnm : n ≤ m)
    (hold : ((n : ℝ) / m) ^ ε * M ≤ L)
    (hnew : ∀ k, n ≤ k → k ≤ m → (k : ℝ) ^ 3 * prediction X k ≤ L) :
    PredictionBound ε r m X L := by
  have hnm' : 0 < (m : ℝ) := by exact_mod_cast hn.trans_le hnm
  refine ⟨(mul_nonneg (by positivity) h.nonneg).trans hold, fun k hr hk => ?_⟩
  rcases le_total k n with hkn | hnk
  · calc
      _ = ((n : ℝ) / m) ^ ε * (((k : ℝ) / n) ^ ε * ((k : ℝ) ^ 3 * prediction X k)) := by
        rw [← mul_assoc (((n : ℝ) / m) ^ ε), ← Real.mul_rpow (by positivity) (by positivity), mul_comm
          ((n : ℝ) / m), div_mul_div_cancel₀ (show (n : ℝ) ≠ 0 by positivity)]
      _ ≤ ((n : ℝ) / m) ^ ε * M :=
        mul_le_mul_of_nonneg_left (h.bound k hr hkn) (by positivity)
      _ ≤ L := hold
  · have hkm : ((k : ℝ) / m) ^ ε ≤ 1 := by
      rw [← Real.one_rpow ε]
      exact Real.rpow_le_rpow (by positivity) ((div_le_one hnm').2 (by exact_mod_cast hk)) hε
    exact (mul_le_of_le_one_left (mul_nonneg (by positivity) (prediction_nonneg X k)) hkm).trans
      (hnew k hnk hk)

/-- Within an interval it suffices to retain the whole old bound. -/
theorem extend_preserving (h : PredictionBound ε r n X M) (hε : 0 ≤ ε)
    (hn : 0 < n) (hnm : n ≤ m) (hold : M ≤ L)
    (hnew : ∀ k, n ≤ k → k ≤ m → (k : ℝ) ^ 3 * prediction X k ≤ L) :
    PredictionBound ε r m X L := by
  apply h.extend hε hn hnm _ hnew
  refine (mul_le_of_le_one_left h.nonneg ?_).trans hold
  have hnm' : 0 < (m : ℝ) := by exact_mod_cast hn.trans_le hnm
  exact Real.rpow_le_one (by positivity) ((div_le_one hnm').2 (by exact_mod_cast hnm)) hε

/-- At the doubling endpoint the attenuation is exactly `(1/2)^ε`. -/
theorem double (h : PredictionBound ε r n X M) (hε : 0 ≤ ε) (hn : 0 < n)
    (hold : (1 / 2 : ℝ) ^ ε * M ≤ L)
    (hnew : ∀ k, n ≤ k → k ≤ 2 * n → (k : ℝ) ^ 3 * prediction X k ≤ L) :
    PredictionBound ε r (2 * n) X L := by
  apply h.extend hε hn (by omega) _ hnew
  have eq : (n : ℝ) / ((2 * n : ℕ) : ℝ) = 1 / 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rwa [eq]

end PredictionBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
