module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Price
import Mathlib.Tactic.Ring

/-! Two calibrated realizations with the same parent word give the
small terminal expectation of their difference against all reports of
the last inner panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Finset TreeJet WordJet
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Exchange.Cost (Rate)
open WordJet.Refine (triangle)
open scoped Classical

attribute [local instance] Forecast.finite Relay.Panel.finite

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] {S Z : Finset Site} {U : Set Site}
    {m j n L : ℕ} {K : Reference.Channel (width m) A} {d : Relay.Fee κ}
    {p : Rate d.k} {F F' G : (↥S → A) → Direction}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {x : X} {i : ℤ}
    {hb : Baseline E s i} {σ δ η : ℝ}
    {R : Relay.System (↥Z → A) κ} {P : Relay.Panel (↥Z → A)}
    (h : S ⊆ Z) (a : Forecast K (table hb S x) U p n j F G)
    (b : Forecast K (table hb S x) U p n j F' G)

theorem near_price (hc : Consistent E s i) (hU : U ⊆ (S : Set Site))
    (hσ : 0 < σ) (hs : ((L:ℝ)+1)*p.low ≤ σ) (hn : n ≤ L)
    (hgap : σ ≤ p.decay/4) (hsm : Bundle.Small p L j)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (he : η ≤ p.τ j)
    (hq : R.law = table hb Z x) (hr : d.r = Arm.test σ d.k j)
    (hp : P.region ⊆ U) (ht : Located P.kernel U)
    (ha : (table hb Z x).Faithful ((lift h a.T).join P.kernel) d.k (Arm.test σ d.k j) δ η)
    (hb' : (table hb Z x).Faithful ((lift h b.T).join P.kernel) d.k (Arm.test σ d.k j) δ η) :
    Relay.Near.Price R d P (output h a-output h b) (4*exp (-(p.decay/4)*j))
      (exp (σ*j)+exp (σ*j)) := by
  have hl : p.low ≤ σ :=
    (le_mul_of_one_le_left p.low_pos.le (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans hs
  refine ⟨?_,?_⟩
  · rw [hr]
    exact ((Forecast.guard h a hσ hn hs).sub (Forecast.guard h b hσ hn hs)).mono
      (Set.compl_subset_compl.mpr hp) le_rfl
  intro H hH Y hY
  rw [hr] at hY
  have h₁ := Forecast.inside h a hc hU hσ hl hn hgap hsm hd hd' he ha ht hH hY
  have h₂ := Forecast.inside h b hc hU hσ hl hn hgap hsm hd hd' he hb' ht hH hY
  rw [← neg_sub,map_neg_eq_map] at h₂
  have eq (Q : Model (↥Z → A)) (f g : (↥Z → A) → Direction) :
      Q.law (f-g) = Q.law f - Q.law g := by
    simp only [Model.law,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [hr,hq,sub_mul,eq]
  exact (triangle ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
