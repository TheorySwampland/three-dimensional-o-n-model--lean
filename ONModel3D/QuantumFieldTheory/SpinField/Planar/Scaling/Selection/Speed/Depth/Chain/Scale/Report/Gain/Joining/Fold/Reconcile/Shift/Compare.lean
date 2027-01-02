module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Joint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compare the entire word through the common parent vector. For a four-width error the midpoint is measured on the same cylinder, so no extra choice of a sensor or a reference unit is required. -/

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

open WordJet.Refine (triangle)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
theorem Calibrated.near (h : Calibrated hc hb lab x p n₀ P ρ)
    (hj : 25*width m ≤ j) (hn : Fintype.card ι ≤ j) (hP : Fintype.card ι ≤ P)
    (hu : Scene m j n₀ ρ u) (hv : Scene m j n₀ ρ v) (he : ∀ i, Near m (u i) (v i)) :
    testNorm k 1 (raw lab U s j x u (fun i => (hu.place i).position.point) -
      raw lab U s j x v (fun i => (hv.place i).position.point)) ≤ 2*exp (-(p.decay/2)*j) := by
  let y (i) := common m (u i) (v i)
  have h₁ := h.compare hj hn hP (v := y) hu (fun i => (he i).parent)
  have h₂ := h.compare hj hn hP (v := y) hv (fun i => (he i).other)
  rw [← neg_sub,map_neg_eq_map] at h₂
  rw [two_mul]
  exact (triangle ..).trans (add_le_add h₁ h₂)

theorem Close.refl (m : ℕ) (a : Signal.Mark) : Close m a a :=
  ⟨rfl,by rw [sub_self,norm_zero]; positivity⟩

theorem Near.close (h : Near m a b) : Close m a b :=
  ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))⟩

set_option maxHeartbeats 900000 in
theorem Calibrated.close (h : Calibrated hc hb lab x p n₀ P (Relay.Positive.inner ρ))
    (hn : Fintype.card ι ≤ j) (hP : Fintype.card ι ≤ P)
    (hu : Margin m j n₀ ρ u) (he : ∀ i, Close m (u i) (v i)) :
    ∀ h₀ : ∀ i, (u i).1 ∈ (box (extentBox m j)), ∀ h₁ : ∀ i, (v i).1 ∈ (box (extentBox m j)),
      testNorm k 1 (raw lab U s j x u h₀ - raw lab U s j x v h₁) ≤
        4*exp (-(p.decay/2)*j) := by
  intro h₀ h₁
  let z (i) := middle (u i) (v i)
  have ha := hu.scene (b := u) (fun i => Close.refl m (u i))
  have hx := hu.scene (b := z) (fun i => (he i).left.close)
  have hy := hu.scene (b := v) he
  have hj : 25*width m ≤ j := (Nat.le_succ _).trans hu.large
  have h₂ := h.near hj hn hP ha hx (fun i => (he i).left)
  have h₃ := h.near hj hn hP hy hx (fun i => (he i).right)
  rw [← neg_sub,map_neg_eq_map] at h₃
  exact ((triangle ..).trans (add_le_add h₂ h₃)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
