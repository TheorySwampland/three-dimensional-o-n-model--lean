module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Translation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move all the raw tests by the same integer vector before paying the cell rounding error. The vector is bounded by the diameter of the two cylinders for a nonempty word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical Reference TreeJet WordJet Real Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open TreeJet.Layout (diameter outer)
open Relay.Positive (divisor)
open Survey (extentBox)
open Exchange.Lift (read at_site)
open Exchange.Cost (Rate)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s n₀ k P : ℕ} {ρ : Spacing} {a b : Signal.Mark}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {p : Rate k}


variable [Nonempty A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {u v c : ι → Signal.Mark} {hb : Baseline U s (-(j:ℤ))}
    {hc : Meet.Mixing.Interior K}

open Filter WordJet.Refine
open Lag.Translate (Tracks)

def cost (p : Rate k) (P : ℕ) : ℝ := P*(p.high+p.cap)+p.decay/2+1

def Mobile (U : ℤ → Expansion ℕ A X) (s j m : ℕ) (x : X) (p : Rate k) (P : ℕ) : Prop :=
  Exchange.Lift.Move U s (-(j:ℤ)) x (box (radius m j)) k (exp (budget m*(j:ℝ)))
    (exp (-cost p P*j)) ∧
  ((k:ℝ)+1)^2 * exp ((P*(p.high+p.cap))*j) * exp (-cost p P*j) ≤ exp (-(p.decay/2)*j) ∧
  5*exp (-(p.decay/2)*j) ≤ exp (-(p.decay/4)*j)

omit [Nonempty A] in
theorem mobile {l : Filter ℕ} {N : ℕ → ℕ}
    (h : Exchange.Shifted l N U) (m P : ℕ) (p : Rate k) :
    ∀ᶠ z : ℕ × ℕ in late l N, ∀ x : X, ‖x‖ ≤ 1 → Mobile U z.1 z.2 m x p P := by
  have h₁ := Adjust.save (show p.decay/2 < p.decay/2+1 by linarith) (((k:ℝ)+1)^2)
  have h₂ := Adjust.save (show p.decay/4 < p.decay/2 by linarith only [p.decay_pos]) 5
  filter_upwards [h k (budget m) (cost p P),late_high.eventually h₁,late_high.eventually h₂,
    late_high.eventually (eventually_ge_atTop 1)] with z hz ha hb hj x hx
  have hr : (radius m z.2:ℝ) ≤ exp (budget m*(z.2:ℝ)) :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two).trans (radius_le m hj)
  refine ⟨hz x hx _ (Critical.Cut.box_subset (Nat.cast_le (α := ℝ) |>.mp
    (hr.trans (Nat.le_ceil _)))),?_,hb⟩
  change ((k:ℝ)+1)^2 * exp (-(p.decay/2+1)*z.2) ≤ _ at ha
  rw [mul_assoc,← exp_add,show (P*(p.high+p.cap))*z.2 + -cost p P*z.2 =
    -(p.decay/2+1)*z.2 by unfold cost; ring]
  exact ha

omit [DecidableEq ι] in
theorem Calibrated.translate (h : Calibrated hc hb lab x p n₀ P ρ)
    (hco : Consistent U s (-(j:ℤ))) (hm : Mobile U s j m x p P) (hj : 1 ≤ j)
    (hu : Scene m j n₀ ρ u) (hP : Fintype.card ι ≤ P)
    (z : Site) (hv : ∀ i, (v i).1 ∈ box (radius m j))
    (he : ∀ i, u i = move z (v i)) :
    testNorm k 1 (raw lab U s j x v hv -
      raw lab U s j x u (fun i => (hu.place i).position.point)) ≤ exp (-(p.decay/2)*j) := by
  have h₀ (i) : (u i).1 ∈ box (radius m j) :=
    Critical.Cut.box_subset (extent m j) (hu.place i).position.point
  rw [raw_same hb hco u _ h₀,raw_table hb,raw_table hb]
  by_cases hi : Nonempty ι
  · obtain ⟨i⟩ := hi
    have h₁ := norm_sub_le (u i).1 (v i).1
    have hz : ‖z‖ ≤ exp (budget m*(j:ℝ)) := by
      have hz' : (u i).1 - (v i).1 = z := by rw [he]; exact add_sub_cancel_right _ _
      rw [hz'] at h₁
      exact h₁.trans ((add_le_add (mem_box_norm.mp (h₀ i)) (mem_box_norm.mp (hv i))).trans
        ((two_mul _).symm.trans_le (radius_le m hj)))
    have ht : Tracks z (word lab U s j x v hv) (word lab U s j x u h₀) := by
      intro y
      refine prod_congr rfl fun a _ => ?_
      simp only [Exchange.Lift.view,Shift.direct,he,move]
    have hd : ∀ i, (u i).2 = (v i).2 := fun i => by rw [he]; rfl
    exact (ht.law hb hco hm.1 hz (exp_pos _) (h.bound hu hP hv hd) (exp_pos _).le).trans hm.2.1
  let : IsEmpty ι := not_nonempty_iff.mp hi
  have he' : word lab U s j x v hv = word lab U s j x u h₀ := by
    funext y
    simp only [word,prod_of_isEmpty]
  rw [he',sub_self,map_zero]
  exact (exp_pos _).le

set_option maxHeartbeats 1200000 in
theorem Calibrated.aligned (h : Calibrated hc hb lab x p n₀ P (Relay.Positive.inner ρ))
    (hco : Consistent U s (-(j:ℤ))) (hm : Mobile U s j m x p P)
    (hn : Fintype.card ι ≤ j) (hP : Fintype.card ι ≤ P)
    (hu : Margin m j n₀ ρ u) (z : Site) (he : ∀ i, Close m (u i) (move z (v i)))
    {T Z : Finset Site} (h₀ : ∀ i, (u i).1 ∈ T) (h₁ : ∀ i, (v i).1 ∈ Z)
    (hv : ∀ i, (v i).1 ∈ box (radius m j)) :
    testNorm k 1 (raw lab U s j x u h₀ - raw lab U s j x v h₁) ≤ exp (-(p.decay/4)*j) := by
  let a (i) := move z (v i)
  have hs := hu.scene (b := u) (fun i => Close.refl m _)
  have ha := hu.scene (b := a) he
  have hj : 1 ≤ j := (Nat.le_add_left ..).trans hu.large
  have h₂ := h.close hn hP hu (v := a) he (fun i => (hs.place i).position.point)
    (fun i => (ha.place i).position.point)
  have h₃ := h.translate hco hm hj ha hP z hv (fun i => rfl)
  rw [← neg_sub,map_neg_eq_map] at h₃
  rw [raw_same hb hco u h₀ (fun i => (hs.place i).position.point),raw_same hb hco v h₁ hv]
  exact ((triangle ..).trans (add_le_add h₂ h₃)).trans ((le_of_eq (by ring)).trans hm.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
