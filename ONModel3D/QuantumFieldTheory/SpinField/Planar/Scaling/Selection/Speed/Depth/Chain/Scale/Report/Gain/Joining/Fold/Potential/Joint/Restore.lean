module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Unit

/-! Changing the fine cutoff changes the predicted insertion by at most the weighted fine error in second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d r : ℕ} {A B D E : ℝ}


open Chain.Scale.Report.Gain.Carrier.Balance (attach Moment)
variable {K : X → Law Y} {W : X → Direction} {T V : Y → Direction} {v : Y → ℝ}
    {M N P I H J : ℝ} {L : X × Y → Direction} {c : Y → Z}

theorem reverse_loss (hq : ∀ g, (attach p K).mean (g ∘ Prod.snd) = q.mean g)
    (hr : 0 < r) (hM : 0 < M) (hN : 0 < N)
    (hD : Residual (attach p K) Prod.snd (c ∘ Prod.snd) (W ∘ Prod.fst)
      (V ∘ Prod.snd) L k r D M N P) (h₈ : BoundedJet p k (2*(2*r)) J (g-h)) :
    BoundedJet q k r (2*M*J*(2*N)) (reverseStep p K W g - reverseStep p K W h) := by
  have h₁ : BoundedJet (attach p K) k (2*(2*r)) (2*M) (W ∘ Prod.fst) :=
    Moment.lower hD.weight hM (by omega) (by omega)
  have h₂ : BoundedJet (attach p K) k (2*r) (2*N)
      (fun x => (project univ (attach p K).mass Prod.snd (W ∘ Prod.fst) x)⁻¹) :=
    Moment.lower hD.inverse hN (by omega) (by omega)
  have hg := (bounded_pull (p := attach p K) (q := p) (a := Prod.fst) (A := J)
    (input_pull p K) (by omega : 0 < 2*(2*r)) k (g-h)).mpr h₈
  have h₃ := conditional_gross (r := r) Prod.snd h₁ h₂ hg
  apply (bounded_pull hq hr k _).mp
  have he : (reverseStep p K W g - reverseStep p K W h) ∘ Prod.snd =
      conditional (attach p K).mass Prod.snd (W ∘ Prod.fst) ((g-h) ∘ Prod.fst) := by
    funext z
    have hu := conditional_sub (attach p K) Prod.snd (W ∘ Prod.fst) (g ∘ Prod.fst) (h ∘ Prod.fst) z
    rw [show (attach p K).mass = jointWeight p K from rfl,reverse_lift,reverse_lift] at hu
    exact hu.symm
  rw [he]
  exact h₃

theorem perturb (hu : Measures p k r A U) (hf : ∀ x, |f x| ≤ 1) (he : BoundedJet p k r E (g-h)) :
    testNorm k 1 (covariance p U f g - covariance p U f h) ≤ 2*(A*E*A) := by
  rw [← covariance_sub]
  exact hu.cost he hf

theorem triangle (k : ℕ) {x y z : Direction}
    (h : testNorm k 1 (x-y) ≤ A) (e : testNorm k 1 (y-z) ≤ B) :
    testNorm k 1 (x-z) ≤ A+B := by
  rw [← sub_add_sub_cancel x y z]
  exact (map_add_le_add _ _ _).trans (add_le_add h e)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
