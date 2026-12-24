module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Word

/-! Reflections of joint tests are involutions and reverse the normal part of a
translation. The invariances of the moments are extended to products over two
independent index sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

theorem reflect_eq_sum (w : Normal) (x : Point 2) (i : Fin 3) :
    w.mirror.reflect x i = ∑ j, x j * w.mirror.reflect (Pi.single j 1) i := by
  have h : x = ∑ j, x j • (Pi.single j 1 : Point 2) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h, map_sum]
  simp [Finset.sum_apply]

theorem flip_some_apply (w : Normal) (v : Test) (i : Fin 3) (y : Point 2) :
    flip w v (some i) y =
      ∑ j, w.mirror.reflect (Pi.single j 1) i * v (some j) (w.mirror.reflect y) := by
  simp only [flip, sum_apply, smul_apply, smul_eq_mul, compFlip_apply]

theorem flip_flip (w : Normal) (v : Test) : flip w (flip w v) = v := by
  funext a
  ext y
  cases a with
  | none =>
    change v none (w.mirror.reflect (w.mirror.reflect y)) = _
    rw [w.mirror.reflect_involutive]
  | some i =>
    simp only [flip_some_apply, Finset.mul_sum, w.mirror.reflect_involutive y]
    rw [Finset.sum_comm]
    have h (k : Fin 3) : ∑ j, w.mirror.reflect (Pi.single j 1) i *
        (w.mirror.reflect (Pi.single k 1) j * v (some k) y) =
        (if i = k then 1 else 0) * v (some k) y := by
      have h1 := reflect_eq_sum w (w.mirror.reflect (Pi.single k 1)) i
      rw [w.mirror.reflect_involutive, Pi.single_apply] at h1
      rw [h1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem flip_shift (w : Normal) (x : Point 2) (v : Test) :
    flip w (shift x v) = shift (w.mirror.reflect x) (flip w v) := by
  funext a
  ext y
  have h : w.mirror.reflect (y - w.mirror.reflect x) = w.mirror.reflect y - x := by
    rw [map_sub, w.mirror.reflect_involutive]
  cases a with
  | none =>
    change v none (w.mirror.reflect y - x) = v none (w.mirror.reflect (y - w.mirror.reflect x))
    rw [h]
  | some i => simp only [flip_some_apply, shift_apply, h]

theorem shift_shift (x y : Point 2) (v : Test) : shift x (shift y v) = shift (y + x) v := by
  funext a
  ext z
  simp only [shift_apply]
  rw [sub_sub, add_comm x y]

theorem shift_zero (v : Test) : shift 0 v = v := by
  funext a
  ext z
  rw [shift_apply, sub_zero]

theorem Compact.shift {v : Test} (hv : Compact v) (x : Point 2) : Compact (shift x v) :=
  fun a => (hv a).comp_homeomorph (Homeomorph.subRight x)

theorem hasCompactSupport_sum {J : Type} (s : Finset J) {f : J → RealTest}
    (h : ∀ j ∈ s, HasCompactSupport (⇑(f j))) : HasCompactSupport (⇑(∑ j ∈ s, f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (⇑(∑ j ∈ (∅ : Finset J), f j) : Point 2 → ℝ) = 0 := by
      funext y
      simp
    rw [he]
    exact HasCompactSupport.zero
  | insert j s hj ih =>
    have he : (⇑(∑ j ∈ insert j s, f j) : Point 2 → ℝ) = ⇑(f j) + ⇑(∑ j ∈ s, f j) := by
      funext y
      rw [Finset.sum_insert hj]
      rfl
    rw [he]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Compact.flip {v : Test} (hv : Compact v) (w : Normal) : Compact (flip w v) := by
  have h (a) : HasCompactSupport (⇑(compFlip w (v a))) :=
    (hv a).comp_homeomorph w.mirror.reflect.toHomeomorph
  intro a
  cases a with
  | none => exact h none
  | some i =>
    refine hasCompactSupport_sum _ fun j _ => ?_
    exact (h (some j)).smul_left (f := fun _ => w.mirror.reflect (Pi.single j 1) i)

theorem Compact.append {n k : ℕ} {v : Fin n → Test} {w : Fin k → Test} (hv : ∀ i, Compact (v i))
    (hw : ∀ i, Compact (w i)) (i : Fin (n + k)) : Compact (Fin.append v w i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact hv j
  · rw [Fin.append_right]
    exact hw j

/-- Products over two independent index sets are products over one index set. -/
theorem exists_append {n k : ℕ} (s : Finset (Fin n)) (t : Finset (Fin k)) :
    ∃ u : Finset (Fin (n+k)), ∀ {𝒜 : Type} [CommRing 𝒜] (F : Test → 𝒜) (v : Fin n → Test)
      (w : Fin k → Test), ∏ i ∈ u, F (Fin.append v w i) = (∏ i ∈ s, F (v i)) * ∏ i ∈ t, F (w i) := by
  classical
  refine ⟨Finset.univ.filter fun i => Fin.addCases (motive := fun _ => Prop) (· ∈ s) (· ∈ t) i,
    fun F v w => ?_⟩
  rw [Finset.prod_filter, Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
    Finset.prod_ite_mem, Finset.univ_inter]

namespace System

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m) {n k : ℕ}

theorem stationary_mul (x : Point 2) (s : Finset (Fin n)) (t : Finset (Fin k)) {v : Fin n → Test}
    {w : Fin k → Test} (hv : ∀ i, Compact (v i)) (hw : ∀ i, Compact (w i)) :
    S.mean ((∏ i ∈ s, S.field (shift x (v i))) * ∏ i ∈ t, S.field (shift x (w i))) =
      S.mean ((∏ i ∈ s, S.field (v i)) * ∏ i ∈ t, S.field (w i)) := by
  obtain ⟨u, hu⟩ := exists_append s t
  rw [← hu S.field v w, ← hu (fun v => S.field (shift x v)) v w]
  exact S.stationary x _ _ (Compact.append hv hw)

theorem mirror_mul (z : Normal) (s : Finset (Fin n)) (t : Finset (Fin k)) {v : Fin n → Test}
    {w : Fin k → Test} (hv : ∀ i, Compact (v i)) (hw : ∀ i, Compact (w i)) :
    S.mean ((∏ i ∈ s, S.field (flip z (v i))) * ∏ i ∈ t, S.field (flip z (w i))) =
      S.mean ((∏ i ∈ s, S.field (v i)) * ∏ i ∈ t, S.field (w i)) := by
  obtain ⟨u, hu⟩ := exists_append s t
  rw [← hu S.field v w, ← hu (fun v => S.field (flip z v)) v w]
  exact S.mirror z _ _ (Compact.append hv hw)

end System

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
