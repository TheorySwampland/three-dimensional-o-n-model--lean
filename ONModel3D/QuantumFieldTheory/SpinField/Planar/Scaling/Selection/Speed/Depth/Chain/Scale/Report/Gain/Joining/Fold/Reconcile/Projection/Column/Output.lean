module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Forecast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the same calibrated exterior report against the clipped center
and the final relay panel. In the second test it can also be changed
to the common parent word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Reference TreeJet WordJet Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Exchange.Cost (Rate)
open scoped Classical

variable {A : Type} [Fintype A] {S : Finset Site}
    {m j k n : ℕ} {Q : Model (↥S → A)} {U : Set Site}
    {K : Channel (width m) A} {p : Rate k} {F G : (↥S → A) → Direction}

open Real (exp exp_pos)
open Meet.Reading (project)
open WordJet.Refine (triangle)

variable [Nonempty A] {X J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype J]
    {E : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {i : ℤ}
    {hb : Baseline E s i}
    {Z : Finset Site} {Y : (↥Z → A) → Direction} {P : Kernel (↥Z → A) J}
    {v : J → Direction} {σ H δ η : ℝ} {L : ℕ}

attribute [local instance] Forecast.finite

local notation "q" => Arm.test σ k j
variable (h : S ⊆ Z)

def output (t : Forecast K Q U p n j F G) := report (lift h t.T) t.first

set_option maxHeartbeats 1000000

theorem Forecast.replay (t : Forecast K (table hb S x) U p n j F G)
    (hc : Consistent E s i) (hU : U ⊆ (S : Set Site))
    (hσ : 0 < σ) (hs : p.low ≤ σ) (hy : Guard k q U Y H) :
    testNorm k q ((table hb Z x).law ((F ∘ project h)*Y) -
      (table hb Z x).law (output h t*Y)) ≤ cost p n j * (exp (σ*j)*H) := by
  rw [output,lift_report]
  exact Column.replay hb hc h hU t.remote hσ (TreeJet.test_le p.positive k j)
    ((order hs).trans (p.radius j)) hy t.pair.fine

theorem Forecast.inside (t : Forecast K (table hb S x) U p n j F G)
    (hc : Consistent E s i) (hU : U ⊆ (S : Set Site))
    (hσ : 0 < σ) (hs : p.low ≤ σ) (hn : n ≤ L)
    (hgap : σ ≤ p.decay/4) (hsm : Bundle.Small p L j)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (he : η ≤ p.τ j)
    (hp : (table hb Z x).Faithful ((lift h t.T).join P) k q δ η)
    (ht : Located P U) (hH : 0 ≤ H) (hv : ∀ i, testNorm k q (v i) ≤ H) :
    testNorm k q ((table hb Z x).law (output h t * report P v) -
      (table hb Z x).law ((G ∘ project h) * report P v)) ≤ 2 * exp (-(p.decay/4)*j)*H :=
  (Side.inside hb hc h hU t.remote hσ (TreeJet.test_le p.positive k j)
    (p.radius j) (order hs) hd (size_pos ..).le t.pair hp ht hH hv).trans
      (mul_le_mul_of_nonneg_right (gap hsm hn hd' he hσ hgap) hH)

omit [Nonempty A] in
theorem Forecast.guard (t : Forecast K Q U p n j F G)
    (hσ : 0 < σ) (hn : n ≤ L) (hs : ((L:ℝ)+1)*p.low ≤ σ) :
    Guard k q Uᶜ (output h t) (exp (σ*j)) := by
  have ht : Located (lift h t.T) Uᶜ := by
    intro a b ha
    exact (lift_bundle h t.packet).reads fun l hl =>
      ha l (fun hr => Set.disjoint_left.mp t.remote hl hr)
  exact ht.guard _ (exp_pos _).le fun l =>
    (norm_scale (exp_pos _).le (TreeJet.test_le hσ k j) k _).trans
      (t.first_bound hn hs l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
