module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Erase.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Survey.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Input
import Mathlib.Tactic.Ring

/-! A reader of projection letters with independently erased
inputs. Split the error of each compressed letter into the finite
resolution and the signal lost through erasure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase

open MeasureTheory StatisticalMechanics NonGaussian Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (child grouped combine)
open Recovery.Layer.Match.Draw (variation variation_triangle variation_bind)
open Recovery.Layer.Match.Stair (multiplier)
open Recovery.Letter
open Piece (Row Heights Vector rule slope rule_le read continuous_read)
open Quantize (Plan)
open Carrier.Tier (coarse)
open UniqueCFT.Report (Law)
open Cell (Aligned order)
open Degrade (span Alphabet front)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {q r n k l : ℕ} {Δ m δ : ℝ} {H : Type} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] (T : Plan H (volume : Measure (Heights q)))
    {ν : ProbabilityMeasure Ω} (e : Tag.Gain) (hΔ : Δ < 3/4) (u : Tag.Gain)

def reader (ν : ProbabilityMeasure Ω) (l r : ℕ) (m : ℝ) : Sensor (Alphabet T r) 0 l where
  read σ i := e.mix (rule T r m 0) ((Draw.grid T ν 0 l r m).read σ i)
  measurable i w :=
    (measurable_const.mul ((Draw.grid T ν 0 l r m).measurable i w)).add measurable_const
  support i w _ _ h := congrArg
    (fun y => (1-e.val)*y + e.val*(rule T r m 0).mass w)
      ((Draw.grid T ν 0 l r m).support i w h)

def layer (ν : ProbabilityMeasure Ω) (l r k : ℕ) (m : ℝ) :=
  coarse (grouped (reader T e ν l r m) (span 1 k)) (front T (order q r) hΔ u k)

def size (ν : ProbabilityMeasure Ω) (q r n l : ℕ) (i : Site) (σ : Ω) :=
  1 + ∑ d : ↥(box n), ‖read ν 0 l q r (child n i d) σ‖

def difference (ν : ProbabilityMeasure Ω) (q r n l : ℕ) (i : Site) (Δ : ℝ)
    (a : Word Bool n) (σ : Ω) :=
  ‖partialRead (location l n) q r ν (combine n l) i
    (multiplier ν n l ((width n:ℝ)^Δ)) a σ - read ν 0 (combine n l) q r i σ‖

theorem layer_error (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m) (hu : u.val ≤ δ)
    (hp : Degrade.Accurate T r m δ) (h : Aligned q r l) (i : Site) (σ : Ω) :
    (layer T e hΔ u ν l r k m).distance (Draw.grid T ν 0 (combine (span 1 k) l) r m) i σ ≤
      δ * 100^(k+1) * size ν q r (span 1 k) l i σ +
      slope q r m * (coins e ↥(box (span 1 k))).mean
        (fun a => difference ν q r (span 1 k) l i Δ a σ) := by
  let n := span 1 k
  let p := coins e ↥(box n)
  let x (d : ↥(box n)) := read ν 0 l q r (child n i d) σ
  let K := front T (order q r) hΔ u k
  let R := rule T r m
  let y := read ν 0 (combine n l) q r i σ
  let M := size ν q r n l i σ
  have hM : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
  change variation ((Law.array (fun d => e.mix (R 0) (R (x d)))).bind K) (R y) ≤ _
  rw [mixture,Law.bind_assoc]
  refine (variation_bind ..).trans ?_
  let f (a : Word Bool n) := difference ν q r n l i Δ a σ
  change _ ≤ δ * 100^(k+1) * M + slope q r m * p.mean f
  rw [← p.mean_const_mul,← p.mean_const (δ * 100^(k+1) * M),← p.mean_add]
  refine p.mean_mono fun a => ?_
  let v (d : ↥(box n)) := take (a d) (x d)
  have hv (d : ↥(box n)) : 1 + ‖v d‖ ≤ M := by
    by_cases hd : a d = true
    · simpa only [v,take,hd,ite_true,norm_zero,add_zero] using hM
    rw [show v d = x d from ite_eq_right hd]
    exact add_le_add le_rfl (single_le_sum (f := fun d => ‖x d‖)
      (fun _ _ => norm_nonneg _) (mem_univ d))
  have hh := (Degrade.front_good (order q r) hΔ hm hu hp hM k v hv).2
  let z := Degrade.signal (order q r) Δ (Degrade.join (order q r) Δ) k v
  refine (variation_triangle _ (R z) _).trans (add_le_add (hh.trans_eq ?_) ?_)
  · ring
  refine (rule_le T hm _ _).trans_eq ?_
  rw [norm_sub_rev]
  unfold z v x
  rw [front_signal hν h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase
end
