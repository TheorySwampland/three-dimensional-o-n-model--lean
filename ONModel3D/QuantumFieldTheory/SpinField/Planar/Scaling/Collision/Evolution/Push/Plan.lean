module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General

/-! Adding an innermost layer preserves the paired plan. Separation
from the old layers only needs to be checked at their larger radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Collision.Ring (Stack Zone Profile ProfileAt PairedAt factor)

section

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack}

theorem FitsAt.empty (Q : BudgetAt ν z Γ) (A : Band) : FitsAt Q A Stack.empty := by
  refine ⟨⟨?_, fun j => Fin.elim0 j, Q.tiny⟩, fun j => Fin.elim0 j⟩
  exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
    fun j => Fin.elim0 j, (Stack.empty_total Q.M).trans_le Q.total, Q.leak.le, Q.small⟩

theorem FitsAt.push (hs : FitsAt Q A S) {t r : ℝ} {D : Zone}
    (hp : ProfileAt Γ Q.C r D) (hD : Safe A r D)
    (hr : ∀ j, r ≤ S.radius j)
    (ho : ∀ j, Γ.rate (S.radius j) ≤ Q.η * Γ.rate r)
    (hd : ∀ j, ∀ x ∈ D.region, ∀ y ∈ (S.zone j).region, S.radius j / 4 ≤ dist x y)
    (ht : Q.M * |t| ≤ 1/16) (hb : Q.M * |t| + S.total Q.M ≤ Q.T) :
    FitsAt Q A (S.push r D t) := by
  have h : PairedAt Γ Q.C Q.M Q.T Q.η S.radius S.zone S.dose := hs.strong
  refine ⟨⟨?_, Fin.cases ht h.small_pair, Q.tiny⟩, Fin.cases hD hs.safe⟩
  refine ⟨Fin.cases hp h.profile, ?_, ?_, Fin.cases (ht.trans (by norm_num)) h.small,
    (S.push_total r D t Q.M).trans_le hb, Q.leak.le, Q.small⟩
  · intro j k
    cases j using Fin.cases <;> cases k using Fin.cases
    · exact fun hne => (hne rfl).elim
    · exact fun _ => hd _
    · intro _ x hx y hy
      rw [dist_comm]
      exact (div_le_div_of_nonneg_right (hr _) (by norm_num : (0:ℝ) ≤ 4)).trans
        (hd _ y hy x hx)
    · exact fun hne => h.apart _ _ (fun he => hne (congrArg Fin.succ he))
  · intro j k hjk
    cases k using Fin.cases with
    | zero => exact (Nat.not_lt_zero j.val hjk).elim
    | succ k =>
      cases j using Fin.cases with
      | zero => exact ho k
      | succ j => exact h.order j k (Fin.succ_lt_succ_iff.mp hjk)

end

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem Fits.empty (Q : Budget ν z Δ) (A : Band) : Fits Q A Stack.empty :=
  (FitsAt.empty Q.general A).original

theorem Fits.push (hs : Fits Q A S) {t r : ℝ} {D : Zone}
    (hp : Profile Δ Q.C r D) (hD : Safe A r D)
    (hr : ∀ j, r ≤ S.radius j)
    (ho : ∀ j, factor Δ (S.radius j) ≤ Q.η * factor Δ r)
    (hd : ∀ j, ∀ x ∈ D.region, ∀ y ∈ (S.zone j).region, S.radius j / 4 ≤ dist x y)
    (ht : Q.M * |t| ≤ 1/16) (hb : Q.M * |t| + S.total Q.M ≤ Q.T) :
    Fits Q A (S.push r D t) :=
  (hs.general.push hp.general hD hr ho hd ht hb).original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
