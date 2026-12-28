module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Push.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Push.Plan

/-! The same dyadic margin works at every mesh. Adding a new
innermost layer preserves the two-copy plan and the geometric
separations of the original stack. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open Collision.Ring (Stack Zone ProfileAt PairedAt)
open Collision.Evolution (Safe Room Fresh barrier_gap le_dist_of_near ring_near_at)
open Vertical (center barrier Dyadic shellAt)
open NonGaussian.Harmonic.Spatial (unit unit_pos unit_zero)
open Replica.Free (Legs)
open scoped Topology

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    {A : Evolution.Band} {S : Stack} {c r : ℝ} {e : Bool} {n : ℕ} {P N : Legs} {x : Point 2}

theorem FitsAt.empty (Q : BudgetAt ν z Γ) (A : Evolution.Band) : FitsAt Q A Stack.empty := by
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

theorem FitsAt.room (h : FitsAt Q A S) : ∃ c : ℝ, Dyadic c ∧ Room A S c := by
  have ht : Tendsto (fun m : ℕ => 16 * unit m) atTop (𝓝 0) := by
    simpa only [id_eq, mul_zero] using (unit_zero tendsto_id).const_mul (16 : ℝ)
  have hs : ∀ᶠ m : ℕ in atTop, ∀ j, 16 * unit m ≤ S.radius j :=
    eventually_all.mpr fun j => ht.eventually_le_const (h.strong.profile j).pos
  obtain ⟨m, hm, hr⟩ := ((ht.eventually_le_const A.pos).and hs).exists
  exact ⟨unit m, ⟨m, rfl⟩, unit_pos m, hm, hr⟩

theorem FitsAt.shelters_at (hc : Room A S c) (hs : FitsAt Q A S) (e : Bool) :
    (barrier e c).shelters S.radius S.zone := by
  intro j y hy
  refine le_trans ?_ (barrier_gap e c ((hs.safe j).band y hy))
  linarith only [hc.inner j, hc.pos]

theorem FitsAt.away_at (hc : Room A S c) (hs : FitsAt Q A S) (hx : x ∈ A.set ∨ dist x (center e) ≤ c)
    (j : Fin S.length) (y : Point 2) (hy : y ∈ (S.zone j).region) :
    max c (S.radius j / 4) ≤ dist x y := by
  rcases hx with hx | hx
  · exact max_le ((show c ≤ A.ρ/2 by linarith only [hc.width,A.pos]).trans
      ((hs.safe j).away x hx y hy)) ((hs.safe j).apart x hx y hy)
  refine le_trans ?_ (le_dist_of_near hx ((hs.safe j).band y hy))
  apply max_le <;> linarith only [hc.inner j, hc.pos]

theorem FitsAt.clear_at (hf : Fresh A e c n P N) (hc : Room A S c) (hs : FitsAt Q A S) :
    (barrier e c).Clear n S.radius S.zone c P N where
  gap _ hi := hc.gap (hf.location hi)
  away _ hi j y hy := hs.away_at hc (hf.location hi) j y hy
  plain i hi j hj he := le_trans (by linarith only [hc.width, hc.pos]) (hf.plain i hi j hj he)

theorem FitsAt.ring_apart_at (hc : Room A S r) (hs : FitsAt Q A S) (e : Bool)
    (j : Fin S.length) (x : Point 2) (hx : x ∈ (shellAt e Γ r).region)
    (y : Point 2) (hy : y ∈ (S.zone j).region) : S.radius j / 4 ≤ dist x y :=
  le_trans (by linarith only [hc.inner j, hc.pos])
    (le_dist_of_near (ring_near_at e hc.pos hx) ((hs.safe j).band y hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
