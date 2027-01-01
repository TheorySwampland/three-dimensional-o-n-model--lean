module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Ticket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Time
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the prices of the posterior replacement and the two centered tests into rapid decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward

open Filter Asymptotics Real
open Meet (window PositiveScale)
open Shift.Scale (Bounded Rapid panel radius)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical

variable {l : Filter ℕ} {a : ℕ → ℝ} {R S j : ℕ → ℕ} {B M P : ℕ} {c : ℝ}

variable {P : ℝ} {δ E L U G H : ℕ → ℝ}

open Shift.Scale (constant)

theorem rapid_bill (ha : PositiveScale l a) (hP : 1 ≤ P)
    (hL : Rapid l a L) (hδ : Rapid l a δ) (hU : Bounded l a U)
    (hE : Rapid l a E) (hG : Bounded l a G) (hH : Rapid l a H) (k M d : ℕ) :
    Rapid l a (fun s => L s +
      bill k (panel a M s) d P (δ s) (1+((k:ℝ)+1)*U s) (E s) (G s) (((k:ℝ)+1)*H s)) := by
  have h₁ := constant ha zero_le_one
  have hk := constant ha (by positivity : 0 ≤ (k:ℝ)+1)
  have hu := (hG.mul h₁).mul hG
  have hp := (hE.mul (hu.add hu ha)).mul hG
  have hf := (hp.add hp ha).add ((hG.times (hk.times hH)).mul hG) ha
  have hw := (constant ha (zero_le_one.trans hP)).mul
    (((h₁.add (Shift.Scale.panel_bound ha M)) ha).pow d)
  exact hL.add (((h₁.times hδ).add (hk.times (hw.times hf)) ha).add
    ((h₁.add (hk.mul hU) ha).times hδ) ha) ha

def polynomial (C : ℝ) (M d : ℕ) := C*(1+(M:ℝ))^d

theorem growth (ha : PositiveScale l a) {C : ℝ} (hC : 0 < C)
    {T : ℕ → ℕ} (hT : Bounded l a (fun s => (T s:ℝ))) (d : ℕ) :
    Bounded l a (fun s => polynomial C (T s) d) :=
  (constant ha hC.le).mul (((constant ha zero_le_one).add hT ha).pow d)

def amount (R j : ℕ → ℕ) (a : ℕ → ℝ) (M P k d u v w : ℕ)
    (A B C D E α β γ δ : ℝ) (s : ℕ) :=
  let N := panel a M s
  let G := polynomial B N u
  A*exp (-(α*(N/2:ℕ))) + bill k N d E
    (polynomial D (Horizon.outer a M P s) w * exp (-(δ*span R j a M s)))
    (1+((k:ℝ)+1)*polynomial C N v)
    (G*(exp (-(β*R (j s))) + exp (-(β*N)))) G
    (((k:ℝ)+1)*(C*exp (-(γ*(N/2:ℕ)))))

theorem rapid_amount (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R (j s):ℝ)) (hM : 1 ≤ M)
    {A B C D E α β γ δ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hE : 1 ≤ E) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (P k d u v w : ℕ) :
    Rapid l a (amount R j a M P k d u v w A B C D E α β γ δ) := by
  have hN := Shift.Scale.panel_bound ha M
  have hG := growth ha hB hN u
  have hs (s : ℕ) : span R j a M s ≤ panel a M s/2 := min_le_right ..
  have ht (s : ℕ) : span R j a M s ≤ R (j s) := min_le_left ..
  have hu := decays ha hr hM ht hβ
  have hv := decays ha hr hM (fun s => (hs s).trans (Nat.div_le_self _ 2)) hβ
  exact rapid_bill ha hE ((constant ha hA.le).times (decays ha hr hM hs hα))
    ((growth ha hD (Horizon.outer_bound ha M P) w).times
      (decays ha hr hM (fun _ => le_rfl) hδ))
    (growth ha hC hN v) (hG.times (hu.add hv ha)) hG
    ((constant ha hC.le).times (decays ha hr hM hs hγ)) k M d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward
end
