module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Reflect

/-!
# Transferring a physical power from one mirror to the free wall

The transfer exponent may exceed the desired prediction degree.
All weights use physical lengths. The initial wall needs only the
weaker bound at the larger exponent.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

variable {q C D : ℝ} {a₀ : Spacing} {L r : ℕ}

theorem weighted_le (hp : p ≤ q) (hD : 0 ≤ D) (ha : 0 < a)
    (hau : a ≤ u) (he : b ≤ D * a ^ (-p)) :
    a ^ q * b ≤ D * u ^ (q-p) := by
  calc
    _ ≤ a ^ q * (D * a ^ (-p)) := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ha.le _)
    _ = D * a ^ (q-p) := by rw [sub_eq_add_neg, Real.rpow_add ha, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hau (sub_nonneg.mpr hp)) hD

theorem weighted_iff (hu : 0 < u) :
    u ^ q * b ≤ D * u ^ (q-p) ↔ b ≤ D * u ^ (-p) := by
  rw [sub_eq_add_neg, Real.rpow_add hu, mul_left_comm D,
    mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hu _)]

def TransferAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (p C : ℝ) (r : ℕ) : Prop :=
  ∀ L : ℕ, 2 * r ≤ L → ∀ X, IsBoundedObservable X → DependsOn X (box r : Set Site) →
    ∀ A : ℝ, 0 ≤ A → (∀ h : ℕ, 2 * r ≤ h → h ≤ L → (h : ℝ) ^ p * mirror ν X h ≤ A) →
      (L : ℝ) ^ p * prediction X L ≤ C * ((r : ℝ) ^ p * prediction X r + A)

theorem TransferAt.bound (h : TransferAt ν q C r) (hC : 0 < C)
    (hD : 0 < D) (hp : p ≤ q) (hr : 0 < r) (hL : 2 * r ≤ L)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (hi : (a₀.val * r) ^ q * prediction X r ≤ D * (a₀.val * L) ^ (q-p))
    (hm : ∀ t : ℕ, 2 * r ≤ t → t ≤ L → mirror ν X t ≤ D * (a₀.val * t) ^ (-p)) :
    prediction X L ≤ (C * (D + D)) * (a₀.val * L) ^ (-p) := by
  have ha := a₀.property
  have hl : 0 < a₀.val * L := mul_pos ha (Nat.cast_pos.mpr (by omega))
  let A := D * (a₀.val * L) ^ (q-p)
  have hA : 0 < A := mul_pos hD (Real.rpow_pos_of_pos hl _)
  have haq := Real.rpow_pos_of_pos ha q
  have hh (t : ℕ) (ht : 2 * r ≤ t) (ht' : t ≤ L) :
      (t : ℝ) ^ q * mirror ν X t ≤ A / a₀.val ^ q := by
    rw [le_div_iff₀ haq, mul_comm, ← mul_assoc, ← Real.mul_rpow ha.le (Nat.cast_nonneg _)]
    exact weighted_le hp hD.le (mul_pos ha (Nat.cast_pos.mpr (by omega)))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht') ha.le) (hm t ht ht')
  have hv := mul_le_mul_of_nonneg_left
    (h L hL X hX hx _ (div_pos hA haq).le hh) haq.le
  rw [← weighted_iff (q := q) hl, Real.mul_rpow ha.le (Nat.cast_nonneg L), mul_assoc]
  refine hv.trans ?_
  rw [mul_left_comm, mul_add, ← mul_assoc, ← Real.mul_rpow ha.le (Nat.cast_nonneg r),
    mul_div_cancel₀ _ haq.ne']
  refine (mul_le_mul_of_nonneg_left (add_le_add hi (le_refl A)) hC.le).trans_eq ?_
  unfold A
  rw [← add_mul, mul_assoc]

theorem exists_transfer (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hq : 0 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop, TransferAt ν q C r :=
  Shell.transfers hν ht hq

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
