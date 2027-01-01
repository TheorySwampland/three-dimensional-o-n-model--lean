module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Posterior

/-! A fine insertion stays inside the conditional on the coarse exterior. A coarse observable factors through the full posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)

variable {X Y Z : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)
    {k d : ℕ} {q : Law Y} {c : Y → Z}
    {W : X → Direction} {V : Y → Direction} {L : X × Y → Direction}
    {f : Y → ℝ} {A B E H M N P : ℝ} (g : X → Direction)

set_option maxHeartbeats 700000


def product (g : X → Direction) (f : Y → ℝ) (z : X × Y) := g z.1 * C (f z.2)

def fine (K : X → Law Y) (g : X → Direction) (f : Y → ℝ) (x : X) :=
  g x * blockMean K f x

def coarse (W : X → Direction) (g : X → Direction) (f : Y → ℝ) (y : Y) :=
  reverseStep p K W g y * C (f y)

theorem pull_factor (W : X → Direction) (f : Y → ℝ) :
    conditional (jointWeight p K) Prod.snd (W ∘ Prod.fst) (product g f) =
      coarse p K W g f ∘ Prod.snd := by
  have hs := reverse_lift p K W g
  funext z
  have he : (fun t : X × Y => (W ∘ Prod.fst) t * product g f t) =
      fun t => ((W ∘ Prod.fst) t * (g ∘ Prod.fst) t) * C (f t.2) :=
    funext fun _ => (mul_assoc _ _ _).symm
  change conditional _ _ _ _ z =
    (reverseStep p K W g ∘ Prod.snd) z * C (f z.2)
  rw [← hs,conditional,conditional,he,project_mul (b := Prod.snd)
    (V := fun t : X × Y => C (f t.2)) _ _ (fun _ _ h => congrArg (fun y => C (f y)) h)]
  exact mul_right_comm _ _ _

theorem ignored (h : Independent K c f) (W : X → Direction) :
    conditional (jointWeight p K) (c ∘ Prod.snd) (W ∘ Prod.fst) (product g f) =
      conditional (jointWeight p K) (c ∘ Prod.snd) (W ∘ Prod.fst) (fine K g f ∘ Prod.fst) := by
  funext z
  rw [conditional,conditional]
  refine congrArg (· * (project univ (jointWeight p K) (c ∘ Prod.snd) (W ∘ Prod.fst) z)⁻¹) ?_
  let B := fun x => W x * g x
  have he : (fun t : X × Y => (W ∘ Prod.fst) t * product g f t) =
      fun t => B t.1 * C (f t.2) := funext fun _ => (mul_assoc _ _ _).symm
  have he' : (fun t : X × Y => (W ∘ Prod.fst) t * (fine K g f ∘ Prod.fst) t) =
      fun t => B t.1 * C ((K t.1).mean f) := funext fun _ => (mul_assoc _ _ _).symm
  rw [he,he',project_average,project_average _ (c ∘ Prod.snd)
    (fun t => B t.1 * C ((K t.1).mean f))]
  refine congrArg (C (mass univ (jointWeight p K) (c ∘ Prod.snd) z)⁻¹ * ·) ?_
  rw [average,average,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  refine (sum_output p K c B x z f).trans (Eq.trans ?_
    (sum_output p K c B x z (fun _ => (K x).mean f)).symm)
  have hm : (K x).mean (fun y => seen c z.2 y * (K x).mean f) =
      (K x).mean (seen c z.2) * (K x).mean f := by
    simp only [Law.mean,← mul_assoc,← sum_mul]
  rw [h x z.2,hm]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
