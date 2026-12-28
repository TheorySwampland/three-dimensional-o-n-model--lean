module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star

/-! Start a reflection track at each star. The two tracks meet at a
common plane. Each contributes one copy of the mass factor to the
squared pairing. Only the scalar weights are needed at the two starting
planes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Dipole
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Stress.Fixed.Construction.WallGate (ExteriorPin)

variable {A B : Finset Site} {a b : Site} {β t C : ℝ} {n : Normal} {R : ℕ}
    {p q : ℕ → ℤ} {δ : ℕ}

private theorem across {ν : ProbabilityMeasure (SpinConfiguration 2)} {k : ℤ}
    (hr : IsReflectionPositiveState ν.toMeasure) (ha : a ∈ A) (hb : b ∈ B) (t : ℝ)
    (hs : ((∀ x ∈ A, n.ht x ≤ k) ∧ (∀ x ∈ B, k ≤ n.ht x)) ∨
          ((∀ x ∈ A, k ≤ n.ht x) ∧ (∀ x ∈ B, n.ht x ≤ k))) :
    realPair ν (mark A a t) (mark B b t) ^ 2 ≤
      echo ν n k (mark A a t) * echo ν n k (mark B b t) := by
  rcases hs with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact Reflection.complex_sq_le hr n (le_refl k)
      A.finite_toSet (fun x hx => hs x hx) B.finite_toSet (fun x hx => ht x hx)
      (continuous_mark _ _ _) (mark_local ha _) (continuous_mark _ _ _) (mark_local hb _)
  · rw [realPair_comm, mul_comm]
    exact Reflection.complex_sq_le hr n (le_refl k)
      B.finite_toSet (fun x hx => ht x hx) A.finite_toSet (fun x hx => hs x hx)
      (continuous_mark _ _ _) (mark_local hb _) (continuous_mark _ _ _) (mark_local ha _)

private theorem Track.near (hp : Track n A p) (hβ : β ∈ Set.Ioc 0 betaChi)
    (ha : a ∈ A) (ht : 0 ≤ t)
    (hpin : ExteriorPin C) (hR : 1 ≤ R) (c : Site)
    (hA : ∀ x ∈ A, ‖x-c‖ ≤ 2 * (R : ℝ))
    (hB : ∀ x ∈ A, 10 * (R : ℝ) ≤ ‖n.mirror (p 0) x - c‖) (δ : ℕ) :
    echo (XY.freeState β) n (p δ) (mark A a t) ≤
      C * mean (XY.freeState β) A a t ^ 2 * Real.exp (-(δ:ℝ) * m β) := by
  have h := Star.joint_le hpin hβ.1.le hβ.2 ht hR c A (A.image (n.mirror (p 0)))
    ha (Finset.mem_image_of_mem _ ha) hA fun x hx => by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact hB y hy
  rw [mean_image (free_regular hβ).reflection, ← sq] at h
  exact (hp.mark_decay hβ ha ht δ).trans (mul_le_mul_of_nonneg_right
    ((echo_le_joint _ _ _ _ _ _).trans h) (Real.exp_pos _).le)

/-- The normalization of the two finite-strength stars cancels. The
resulting bound is uniform in their common coupling parameter. -/
theorem ratio_decay (hp : Track n A p) (hq : Track n B q)
    (he : p δ = q δ)
    (hs : ((∀ x ∈ A, n.ht x ≤ p δ) ∧ (∀ x ∈ B, p δ ≤ n.ht x)) ∨
          ((∀ x ∈ A, p δ ≤ n.ht x) ∧ (∀ x ∈ B, n.ht x ≤ p δ)))
    (hβ : β ∈ Set.Ioc 0 betaChi) (ha : a ∈ A) (hb : b ∈ B)
    (hd : Disjoint A B) (ht : 0 ≤ t) (hC : 0 ≤ C) (hpin : ExteriorPin C)
    (hR : 1 ≤ R) (c d : Site)
    (hA : ∀ x ∈ A, ‖x-c‖ ≤ 2 * (R : ℝ)) (hB : ∀ x ∈ B, ‖x-d‖ ≤ 2 * (R : ℝ))
    (hA' : ∀ x ∈ A, 10 * (R : ℝ) ≤ ‖n.mirror (p 0) x - c‖)
    (hB' : ∀ x ∈ B, 10 * (R : ℝ) ≤ ‖n.mirror (q 0) x - d‖) :
    ratio (XY.freeState β) A B a b t ≤ C * Real.exp (-(δ:ℝ) * m β) := by
  have hr := (free_regular hβ).reflection
  have h := across hr ha hb t hs
  have h₁ := hp.near hβ ha ht hpin hR c hA hA' δ
  have h₂ := hq.near hβ hb ht hpin hR d hB hB' δ
  rw [← he] at h₂
  have hsq := h.trans (mul_le_mul h₁ h₂
    (by rw [he]; exact hq.nonneg hr (continuous_mark _ _ _) (mark_local hb t) δ) (by positivity))
  rw [ratio, div_le_iff₀ (joint_pos ..)]
  have hab := Star.product_le hβ.1.le A B ha hb hd ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hab (by positivity))
  refine le_of_sq_le_sq (hsq.trans_eq ?_) (mul_nonneg (by positivity)
    (mul_nonneg (mean_pos ..).le (mean_pos ..).le))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
