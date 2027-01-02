module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Charge
import Mathlib.Tactic.Ring

/-! Read the two terminal forecasts with a report from the relay panel.
The original parent insertion is tested on its own calibration box,
so only its dependence set and the panel support are compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Finset TreeJet WordJet
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] {S : Finset Site} {U : Set Site}
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η E : ℝ} {T : Kernel (↥S → A) I}
    {F G : (↥S → A) → Direction} {u v : I → Direction}

open Meet.Reading (project)
open Real (exp exp_pos)
open WordJet.Refine (triangle)

variable [Nonempty A] {Z : Finset Site} {D : Set Site} {j : ℕ} {σ δ τ H : ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℤ → Reference.Expansion ℕ A X} {n : ℤ} {l : ℕ} {x : X}
    {J : Type} [Fintype J] {P : Kernel (↥Z → A) J} {Y : J → Direction}
    {W : (↥Z → A) → Direction}

local notation "q" => Arm.test σ k j

theorem replay (hb : Baseline p l n) (hc : Consistent p l n)
    (h : S ⊆ Z) (hD : D ⊆ (S : Set Site)) (hu : Disjoint U D)
    (hσ : 0 < σ) (hr : r ≤ 1) (hq : q ≤ r)
    (hW : Guard k q D W H) (hf : Pair (table hb S x) k r U F G M η) :
    testNorm k q ((table hb Z x).law ((F ∘ project h)*W) -
      (table hb Z x).law ((G ∘ project h)*W)) ≤ η * (exp (σ*j)*H) := by
  have h₀ : 0 ≤ q := (exp_pos _).le
  have hg : Guard k r D W (exp (σ*j)*H) :=
    ⟨mul_nonneg (exp_pos _).le hW.nonneg,hW.region,fun y =>
      (norm_scale (h₀.trans hq) hr k _).trans ((Expense.restore hσ k j _).trans
        (mul_le_mul_of_nonneg_left (hW.bound y) (exp_pos _).le))⟩
  exact (Exchange.reduce h₀ hq k _).trans (apply_external hb hc h hD hu hg hf)

theorem Side.inside (hb : Baseline p l n) (hc : Consistent p l n)
    (h : S ⊆ Z) (hD : D ⊆ (S : Set Site)) (hu : Disjoint U D)
    (hσ : 0 < σ) (hr : r ≤ 1) (hs : s ≤ r) (hq : q ≤ s)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hf : Side (table hb S x) k r s U T F G u v M B η E)
    (hp : (table hb Z x).Faithful ((lift h T).join P) k q δ τ)
    (ht : Located P D) (hH : 0 ≤ H) (hy : ∀ i, testNorm k q (Y i) ≤ H) :
    testNorm k q ((table hb Z x).law (report (lift h T) u * report P Y) -
      (table hb Z x).law ((G ∘ project h) * report P Y)) ≤
      ((1+δ)*E + 2*τ*B + η * exp (σ*j))*H := by
  have h₀ : 0 ≤ q := (exp_pos _).le
  have h₁ := hq.trans hs
  have hz : (table hb Z x).fare (lift h T) k q (u-v) ≤ E := by
    rw [lift_fare h T hb hc]
    exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (Exchange.reduce h₀ hq _ _) ((table hb S x).charge_nonneg T i))).trans hf.gap
  have hm := Relay.Compare.correction hp hδ hB hH
    (fun i => (Exchange.reduce h₀ h₁ _ _).trans (hf.second i))
    (fun i => (Exchange.reduce h₀ h₁ _ _).trans (hf.first i)) hy hz
  rw [← neg_sub,map_neg_eq_map] at hm
  have hg := replay hb hc h hD hu hσ hr h₁ (ht.guard Y hH hy) hf.parent
  rw [← neg_sub,map_neg_eq_map] at hg
  exact (triangle ..).trans ((add_le_add hm hg).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
