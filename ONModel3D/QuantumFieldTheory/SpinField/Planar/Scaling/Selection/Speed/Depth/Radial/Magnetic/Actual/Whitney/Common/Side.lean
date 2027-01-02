module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Stability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replace bounded inner data by their true inputs in one law, then localize to the smaller posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Nest (law total response localValue)
open Update.Clip (order reach)
open WordJet (read)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p p' q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hz : ∀ S x, 0 < entries z S x}
    {ε C y : ℝ} {I : ℕ} {h : s ≤ N}

open Chain.Scale.Report.Gain (mean_lift)

def cost (d : ℕ) : ℝ := 2*(Bounds.fee d+1)

omit [Nonempty A] in
theorem extend (hq : ∀ S x, 0 < entries q S x) (h : s ≤ N)
    {F : Word A s → ℝ} (hf : Moment (table q hq (box s)) k C F) :
    Moment (table q hq (box N)) k C (F ∘ extract h) :=
  ((show Image (table q hq (box N)) (table q hq (box s)) (extract h) from
    Image.of_mean (mean_lift hq (box_subset h))).moment F).mpr hf

omit [Nonempty A] in
theorem split {F G : Word A N → ℝ} (hk : 0 < k) (hy : 4*y ≤ 1)
    (hf : Moment (table q hq (box N)) k y F) (hg : Moment (table q hq (box N)) k y G) :
    Moment (table q hq (box N)) k 1 (F+G) :=
  (hf.add hg hk).mono (by linarith only [hy])

theorem side (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) (ht : K.push q = z)
    (hk : 0 < k) (hy : 0 < y) (hu : 4*y ≤ 1) (hε : 0 ≤ ε)
    (hH : Moment (table q hq (box (combine N m))) (order d k) y (energy H (combine N m)))
    (hV : Moment (table q hq (box (combine s m))) (order d k) y (energy V (combine s m)))
    {B F G : Word A (combine s m) → ℝ} (hB : ∀ x, |B x| ≤ y) (hG : ∀ x, |G x| ≤ 1)
    (he : Moment (table q hq (box (combine s m))) (order d k) ε (energy V (combine s m) - B))
    (hf : Moment (table q hq (box (combine s m))) (order d k) ε (F-G))
    (hn : Moment (table z hz (box N)) k ε (fun x =>
      WordJet.read d (Nest.response hc hq h H V F x) - localValue hc hq d (H+V) F (extract h x))) :
    Moment (table z hz (box N)) k (cost d*ε)
      (outer hc hq h H d B G - localValue hc hq d (H+V) F ∘ extract h) := by
  have ho : 0 < order d k := hk.trans_le (le_max_left ..)
  have h₀ := combine_mono m h
  have h₁ := split ho hu hH (extend hq h₀ hV)
  have h₂ := split ho hu hH (Moment.uniform _ _ hy.le (fun x => hB (extract h₀ x)))
  have h₃ := Moment.uniform (table q hq (box (combine N m))) (order d k)
    (f := G ∘ extract h₀) zero_le_one (fun x => hG _)
  have h₄ : Moment (table q hq (box (combine N m))) (order d k) ε
      (Nest.total h H V m - (energy H (combine N m) + B ∘ extract h₀)) := by
    rw [Nest.total,add_sub_add_left_eq_sub]
    exact extend hq h₀ he
  have hs := Bounds.stability hc hq hz ht hk hε h₁ h₂ h₃ h₄
    (F := F ∘ extract h₀) (extend hq h₀ hf)
  have hx : Moment (table z hz (box N)) k (Bounds.fee d*ε)
      (outer hc hq h H d B G - fun x => WordJet.read d (Nest.response hc hq h H V F x)) := hs.reverse
  refine (triangle hk hx (G := fun x => WordJet.read d (Nest.response hc hq h H V F x)) hn).mono ?_
  exact le_of_eq (by unfold cost; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common
end
