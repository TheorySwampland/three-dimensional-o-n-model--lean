module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Local
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Finite combinations at one inner wall. The same absolute budget
controls the scalar coefficients and all subtracted readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Stress.Fixed
open Window.Ramp.Budget.Plan.Scale
open Selection.Observation.Estimate.Single (spin)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : State} {α C L K : ℝ} {l r : ℕ} {X Y : Observable}

theorem Axis.beta_add (a : Axis ν α C) (hx : IsScalarProbe X) (hy : IsScalarProbe Y) :
    beta ν (X+Y) = beta ν X + beta ν Y := by
  have h := (a.hasCount hx).add (a.hasCount hy) a.free
  have he : mark X 0 + mark Y 0 = mark (X+Y) 0 := (add_mul X Y _).symm
  rw [he] at h
  exact h.value a.free

theorem Local.zero (a : Axis ν α C) (l : ℕ) : Local ν α l 0 0 := by
  have h := a.beta_smul IsScalarProbe.zero 0
  rw [zero_smul,zero_mul] at h
  refine ⟨.zero,fun _ _ _ => rfl,by rw [h,abs_zero],?_⟩
  intro R _ i
  have he : prediction 0 R = 0 := by
    simpa only [zero_smul,abs_zero,zero_mul] using prediction_smul 0 0 R
  rw [mark,zero_mul,h,zero_smul,sub_zero,he,zero_mul,zero_mul]

theorem Local.add (h : Local ν α l X L) (k : Local ν α l Y K) (a : Axis ν α C) :
    Local ν α l (X+Y) (L+K) := by
  have he := a.beta_add h.scalar k.scalar
  refine ⟨h.scalar.add k.scalar,fun _ _ e => congrArg₂ (· + ·) (h.support e) (k.support e),
    by rw [he]; exact (abs_add_le _ _).trans (add_le_add h.bound k.bound),?_⟩
  intro R hr i
  have hi : IsBoundedObservable (spin i) := coordinate_bounded 0 i
  rw [show mark (X+Y) i = mark X i + mark Y i from add_mul X Y (spin i),he,add_smul,add_sub_add_comm,
    add_mul,add_mul]
  exact (prediction_add_le ((mark_bound h.scalar.bounded i).sub (hi.smul _))
    ((mark_bound k.scalar.bounded i).sub (hi.smul _)) R).trans
      (add_le_add (h.outer _ hr i) (k.outer _ hr i))

theorem Local.smul (h : Local ν α l X L) (a : Axis ν α C) (w : ℝ) :
    Local ν α l (w • X) (|w| * L) := by
  have he := a.beta_smul h.scalar w
  refine ⟨h.scalar.smul w,fun _ _ e => congrArg (w • ·) (h.support e),?_,?_⟩
  · rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_left h.bound (abs_nonneg w)
  intro R hr i
  have hm : mark (w • X) i = w • mark X i := by
    funext σ
    exact mul_assoc _ _ _
  rw [hm,he,← smul_smul,← smul_sub,prediction_smul]
  exact (mul_le_mul_of_nonneg_left (h.outer _ hr i) (abs_nonneg w)).trans_eq (by ring)

theorem Local.sub (h : Local ν α l X L) (k : Local ν α l Y K) (a : Axis ν α C) :
    Local ν α l (X-Y) (L+K) := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul,sub_eq_add_neg] using h.add (k.smul a (-1)) a

theorem Local.sum {ι : Type*} (a : Axis ν α C) (s : Finset ι)
    {F : ι → Observable} {b : ι → ℝ} (h : ∀ j ∈ s, Local ν α l (F j) (b j)) :
    Local ν α l (∑ j ∈ s, F j) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Local.zero a l
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) a

theorem Axis.shell (a : Axis ν α C) :
    ∃ B > (0:ℝ), ∀ {ι : Type} (s : Finset ι) (z : ι → Site) (w : ι → ℝ)
      (X : ι → Observable) {r : ℕ}, 1 ≤ r →
      (∀ j ∈ s, z j ∈ box (2048*r)) → (∀ j ∈ s, 20*(r:ℝ) < ‖z j‖) →
      (∀ j ∈ s, IsScalarProbe (X j)) → (∀ j ∈ s, DependsOn (X j) (box r : Set Site)) →
      Local ν α (4096*r) (∑ j ∈ s, w j • shift (z j) (X j))
        (B * ∑ j ∈ s, |w j| * prediction (X j) r) := by
  obtain ⟨B,hB,h⟩ := a.shifted
  refine ⟨B,hB,?_⟩
  intro ι s z w X r hr hz hd hx hs
  rw [Finset.mul_sum]
  refine Local.sum a s (fun j hj => ?_)
  rw [mul_left_comm B]
  exact (h hr (hz j hj) (hd j hj) (hx j hj) (hs j hj)).smul a _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
