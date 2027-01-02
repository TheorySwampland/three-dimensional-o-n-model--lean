module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Inner.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Obtain the short-ring numerator at the original height and bound the charge tilt separately. The latter is the actual one-observation marginal of the same expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Inner

open Critical Filter Finset Reference TreeJet WordJet
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Recovery.Letter (Sensor)
open Meet.Mixing (mean)
open Survey (shell thickness extentBox Index)
open Expense (Price Record Deep Census)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {s j m g k n L : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {l : Filter ℕ} {N : ℕ → ℕ}
    {ν : State} {ε η α Z C₀ M H σ W : ℝ} {v : Price ν m ε}
    {q : Letters A} {mark : Fin 2 → A → ℝ} {x : X}
    {hc : Meet.Mixing.Interior K} {a : Signal.Mark}
    {p : List Signal.Mark} {i : Index p}

theorem terminal (v₀ : Deep v hc β U g k (2*n) C₀ M s j)
    (hr : Record K g j [a])
    (hM : 1 ≤ M) (hu : ∀ i x, |mark i x| ≤ M) (hf : Expense.Marked β mark)
    (h₀ : 1 ≤ C₀) (hb : Baseline U s (-(j:ℤ))) (ht : Consistent U s (-(j:ℤ)))
    (hq : ∀ T, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := T) = mean q T)
    (hL : 1 ≤ L) (P : Sensor A 0 L) (hp : Carrier.Spin.Covariant β (Carrier.reader P))
    (he : (Carrier.reader P).draw ν = q)
    (hs : leg ν (a.2.1*width L) ≤ C₀*H*leg ν L)
    (hx : ‖x‖ ≤ 1) (htilt : Census K U s j k (k*(2*n)) x (exp (ε*j))) :
    Cost K g j k n U s mark a x H (exp (ε*j)) := by
  obtain ⟨hv,h₁,h₂,ha,hd⟩ := v₀
  have hj : 1 ≤ j := by have := hr.large'; omega
  have hs' := ha hb x hx L hL P hp (Expense.table_measured hb x (hq (box (extentBox m j))) he)
  have hf' := hr.fund (Middle.only a) hv hM hu hf h₀ h₁ h₂ hs' (H := H) hs
  have hcount := hd x hx
  have hm := hf'.terminal (hcount.price hb hj _ (hr.point_sensed _) (by omega))
    (hcount.price hb hj _ (hr.annulus_sensed _) (by omega))
  refine ⟨hf'.positive,?_,?_⟩
  · unfold numerator mass
    simp_rw [hr.baseline_draw (Middle.only a) hb ht x,hr.raw (Middle.only a) hb ht x]
    exact hm
  have hh := (hr.draw (Middle.only a)).widen ((Nat.le_add_right ..).trans hr.spare)
  exact htilt (k*(2*n)) (by omega) _ hr.sites _ hh

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem pay (v : Price ν m ε)
    (hσ : 0 < σ) (hw : 0 ≤ W)
    (hr : Record K (max g 16) j [reduced σ W (p.get i)])
    (hs : leg ν ((p.get i).2.1*width L) ≤ C₀ *
      Real.sqrt (Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) mark p q i) *
      leg ν L) :
    leg ν ((reduced σ W (p.get i)).2.1*width L) ≤
      max 1 (2*v.C*C₀) * height K g j mark p q i σ W * leg ν L := by
  have hd : 0 < (reduced σ W (p.get i)).2.1 :=
    hr.distance (Middle.only (reduced σ W (p.get i)))
  have h₁ : ((p.get i).2.1*width L:ℕ) ≤
      (2*exp (σ*W))*(((reduced σ W (p.get i)).2.1*width L:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (reduced_lower hd) (Nat.cast_nonneg _)
  have h₂ := Expense.compare v.growth (Nat.mul_pos hd (width_pos _))
    (Nat.mul_le_mul_right _ (reduced_le hσ hw (p.get i))) h₁
  have hC := v.growth.constant_pos
  have hh : 0 ≤ height K g j mark p q i σ W := by unfold height; positivity
  refine h₂.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 (2*v.C*C₀)) hh) (leg_pos v.growth.free _).le)
  unfold height
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Inner
end
