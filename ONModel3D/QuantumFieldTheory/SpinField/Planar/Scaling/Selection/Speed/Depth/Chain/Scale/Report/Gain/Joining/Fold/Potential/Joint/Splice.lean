module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Restore

/-! Restore the full child sum on both sides of a clipped transfer and remove the scalar discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d r : ℕ} {A B D E : ℝ}

open Chain.Scale.Report.Gain.Carrier.Balance (attach)
variable {K : X → Law Y} {W : X → Direction} {T V G : Y → Direction} {v : Y → ℝ}
    {M N P I H J R : ℝ} {L : X × Y → Direction} {c : Y → Z}

def spliceCost (k : ℕ) (A B H M N J E R : ℝ) :=
  2*(A*J*A) + price A B (((k:ℝ)+1)*E) + 2*(H*(2*M*J*(2*N))*H) + 2*(H*R*H)

theorem splice (hq : ∀ g, (attach p K).mean (g ∘ Prod.snd) = q.mean g)
    (hr : 0 < r) (hM : 0 < M) (hN : 0 < N)
    (hD : Residual (attach p K) Prod.snd (c ∘ Prod.snd) (W ∘ Prod.fst)
      (V ∘ Prod.snd) L k r D M N P)
    (hu : Measures p k r A U) (hg : BoundedJet p k r B g)
    (hT : Measures q k r H T)
    (hv : ∀ y, |v y| ≤ 1) (hW : ∀ x, constantCoeff (W x) = 1)
    (h₃ : Sends p K q U W T k E g v)
    (h₀ : Sends p K q U W T k E (fun _ => 1) (fun _ => 1))
    (h₁ : Sends p K q U W T k E g (fun _ => 1))
    (h₂ : Sends p K q U W T k E (fun _ => 1) v)
    (he : BoundedJet p k r J (h-g)) (h₈ : BoundedJet p k (2*(2*r)) J (h-g))
    (a : Direction) (ha : BoundedJet q k r R (fun y => reverseStep p K W h y - (G y + a))) :
    testNorm k 1 (covariance p U (fun x => (K x).mean v) h - covariance q T v G) ≤
      spliceCost k A B H M N J E R := by
  have hr := perturb hT hv (reverse_loss hq hr hM hN hD h₈)
  rw [← neg_sub, map_neg_eq_map] at hr
  exact triangle k (triangle k
    (triangle k (perturb hu (fun x => (K x).abs_mean_bound hv) he)
      (send hu hg hv hW h₃ h₀ h₁ h₂)) hr) (hT.offset hv a ha)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
