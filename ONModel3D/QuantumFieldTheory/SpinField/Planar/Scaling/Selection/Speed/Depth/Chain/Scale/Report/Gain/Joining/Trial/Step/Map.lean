module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin.Rows

/-! Push a weighted trial onto its fine words, preserving the support and test integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (payment payment_mono payment_add payment_scale payment_sum)
open scoped Classical

variable {Ω Θ V I : Type} [Fintype Ω] [Fintype Θ] {R : ℕ}
    {θ : Law Θ} {T : Θ → Pairing V Ω R}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {F G : Θ → Ω → Ω → ℝ}

variable [Fintype V] {W Y : Type} [DecidableEq W] {X : Ω → W}
    {r : Θ → Ω → Ω → ℝ}

/-- Push a weighted restriction of a trial onto its two fine words. -/
def mapped (θ : Law Θ) (T : Θ → Pairing V Ω R) (ξ : Word V (8*R) → Word V (8*R) → ℝ)
    (X : Ω → W) (r : Θ → Ω → Ω → ℝ) (u v : W) : ℝ :=
  cost θ T ξ fun t x w => if X w = v then if X x = u then r t x w else 0 else 0

theorem mapped_nonneg (hξ : ∀ y z, 0 ≤ ξ y z) (hr : ∀ t x w, 0 ≤ r t x w)
    (u v : W) : 0 ≤ mapped θ T ξ X r u v :=
  cost_nonneg hξ fun t x w => ite_nonneg (ite_nonneg (hr t x w) le_rfl) le_rfl

theorem cost_exists (h : cost θ T ξ F ≠ 0) :
    ∃ y z, ξ y z ≠ 0 ∧ ∃ t x w, (T t y z).prob x w ≠ 0 ∧ F t x w ≠ 0 := by
  by_contra he
  apply h
  refine sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
  by_cases hy : ξ y z = 0
  · rw [hy,zero_mul]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun t _ => ?_)
  refine mul_eq_zero_of_right _ (sum_eq_zero fun x _ => sum_eq_zero fun w _ => ?_)
  by_cases hx : (T t y z).prob x w = 0
  · rw [hx,zero_mul]
  exact mul_eq_zero_of_right _ (by
    by_contra hh
    exact he ⟨y,z,hy,t,x,w,hx,hh⟩)

theorem mapped_support {u v : W} (h : mapped θ T ξ X r u v ≠ 0) :
    ∃ y z, ξ y z ≠ 0 ∧ ∃ t x w, (T t y z).prob x w ≠ 0 ∧ X x = u ∧ X w = v := by
  obtain ⟨y,z,hy,t,x,w,hx,hh⟩ := cost_exists h
  split at hh
  next hw =>
    split at hh
    next hu => exact ⟨y,z,hy,t,x,w,hx,hu,hw⟩
    exact (hh rfl).elim
  exact (hh rfl).elim

variable [Fintype W]

theorem mapped_payment (θ : Law Θ) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ)
    (X : Ω → W) (r : Θ → Ω → Ω → ℝ) (g : W → W → ℝ) :
    payment (mapped θ T ξ X r) g = cost θ T ξ (fun t x w => g (X x) (X w) * r t x w) := by
  let A := fun (u v : W) t x w =>
    g u v * (if X w = v then if X x = u then r t x w else 0 else 0)
  have he (u v : W) : mapped θ T ξ X r u v * g u v = cost θ T ξ (A u v) := by
    rw [mul_comm,mapped]
    exact (cost_scale θ T ξ (g u v) _).symm
  unfold payment
  simp_rw [he]
  have hu (u : W) : (∑ v, cost θ T ξ (A u v)) =
      cost θ T ξ (fun t x w => ∑ v, A u v t x w) := (cost_sum θ T ξ univ (A u)).symm
  simp_rw [hu]
  rw [← cost_sum θ T ξ univ (fun u t x w => ∑ v, A u v t x w)]
  simp only [A,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

theorem mapped_column (θ : Law Θ) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ)
    (X : Ω → W) (r : Θ → Ω → Ω → ℝ) (v : W) :
    (∑ u, mapped θ T ξ X r u v) =
      cost θ T ξ (fun t x w => if X w = v then r t x w else 0) := by
  have he := mapped_payment θ T ξ X r (fun _ w => if w = v then 1 else 0)
  simpa only [payment,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,ite_mul,
    one_mul,zero_mul] using he

theorem mapped_row [DecidableEq Y] (θ : Law Θ) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ)
    (X : Ω → W) (r : Θ → Ω → Ω → ℝ) (f : W → Y) (u : Y) :
    (∑ x with f x = u, ∑ w, mapped θ T ξ X r x w) =
      cost θ T ξ (fun t x w => if f (X x) = u then r t x w else 0) := by
  rw [Thin.payment_rows,mapped_payment]
  simp only [ite_mul,one_mul,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
