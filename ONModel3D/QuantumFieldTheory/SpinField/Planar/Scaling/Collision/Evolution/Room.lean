module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General

/-! Choose one dyadic width below the band margin and all existing
radii. The same width works at either endpoint, including for positive
exterior legs near the opposite endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter QFTInfra.Foundation
open Vertical (center barrier Dyadic)
open Collision.Ring (Stack)
open NonGaussian.Harmonic.Spatial (point unit unit_pos unit_zero)
open Replica.Free (Legs)
open scoped Topology

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}
    {c c' δ : ℝ} {e : Bool} {n : ℕ} {P N : Legs} {x : Point 2}

theorem FitsAt.room {Q : BudgetAt ν z Γ} (h : FitsAt Q A S) : ∃ c : ℝ, Dyadic c ∧ Room A S c := by
  have ht : Tendsto (fun m : ℕ => 16 * unit m) atTop (𝓝 0) := by
    simpa only [id_eq, mul_zero] using (unit_zero tendsto_id).const_mul (16 : ℝ)
  have hs : ∀ᶠ m : ℕ in atTop, ∀ j, 16 * unit m ≤ S.radius j :=
    eventually_all.mpr fun j => ht.eventually_le_const (h.strong.profile j).pos
  obtain ⟨m, hm, hr⟩ := ((ht.eventually_le_const A.pos).and hs).exists
  exact ⟨unit m, ⟨m, rfl⟩, unit_pos m, hm, hr⟩

theorem Room.mono (hc : Room A S c) (hδ : 0 < δ) (hle : δ ≤ c) : Room A S δ where
  pos := hδ
  width := (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 16)).trans hc.width
  inner j := (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 16)).trans (hc.inner j)

theorem Fresh.mono (hf : Fresh A e c n P N) (hle : c ≤ c') : Fresh A e c' n P N where
  left l hl := (hf.left l hl).imp_right fun h => h.trans hle
  right := hf.right
  plain := hf.plain

theorem Room.shelters_at {Q : BudgetAt ν z Γ} (hc : Room A S c) (hs : FitsAt Q A S) (e : Bool) :
    (barrier e c).shelters S.radius S.zone := by
  intro j y hy
  refine le_trans ?_ (barrier_gap e c ((hs.safe j).band y hy))
  linarith only [hc.inner j, hc.pos]

theorem Fresh.location (hf : Fresh A e c n P N) {l : Bool × Site} (hl : l ∈ P ++ N) :
    point n l.2 ∈ A.set ∨ dist (point n l.2) (center (!e)) ≤ c :=
  (List.mem_append.mp hl).elim (hf.left l) (fun h => Or.inl (hf.right l h))

theorem Room.gap (hc : Room A S c) (hx : x ∈ A.set ∨ dist x (center (!e)) ≤ c) :
    c ≤ (barrier e c).gap x := by
  rcases hx with hx | hx
  · refine le_trans ?_ (barrier_gap e c (A.time x hx))
    linarith only [hc.width, hc.pos]
  have hd := (barrier e c).gap_sub_le_dist (center (!e)) x
  rw [opposite_gap, dist_comm] at hd
  linarith only [hd, hx, hc.width, A.small]

theorem Room.away_at {Q : BudgetAt ν z Γ} (hc : Room A S c) (hs : FitsAt Q A S) (hx : x ∈ A.set ∨ dist x (center e) ≤ c)
    (j : Fin S.length) (y : Point 2) (hy : y ∈ (S.zone j).region) :
    max c (S.radius j / 4) ≤ dist x y := by
  rcases hx with hx | hx
  · exact max_le ((show c ≤ A.ρ/2 by linarith only [hc.width,A.pos]).trans
      ((hs.safe j).away x hx y hy)) ((hs.safe j).apart x hx y hy)
  refine le_trans ?_ (le_dist_of_near hx ((hs.safe j).band y hy))
  apply max_le <;> linarith only [hc.inner j, hc.pos]

theorem Fresh.clear_at {Q : BudgetAt ν z Γ} (hf : Fresh A e c n P N) (hc : Room A S c) (hs : FitsAt Q A S) :
    (barrier e c).Clear n S.radius S.zone c P N where
  gap _ hi := hc.gap (hf.location hi)
  away _ hi j y hy := hc.away_at hs (hf.location hi) j y hy
  plain i hi j hj he := le_trans (by linarith only [hc.width, hc.pos]) (hf.plain i hi j hj he)

theorem Fits.room (h : Fits Q A S) : ∃ c : ℝ, Dyadic c ∧ Room A S c :=
  h.general.room

theorem Room.shelters (hc : Room A S c) (hs : Fits Q A S) (e : Bool) :
    (barrier e c).shelters S.radius S.zone :=
  hc.shelters_at hs.general e

theorem Room.away (hc : Room A S c) (hs : Fits Q A S) (hx : x ∈ A.set ∨ dist x (center e) ≤ c)
    (j : Fin S.length) (y : Point 2) (hy : y ∈ (S.zone j).region) :
    max c (S.radius j / 4) ≤ dist x y :=
  hc.away_at hs.general hx j y hy

theorem Fresh.clear (hf : Fresh A e c n P N) (hc : Room A S c) (hs : Fits Q A S) :
    (barrier e c).Clear n S.radius S.zone c P N :=
  hf.clear_at hc hs.general

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
