module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Aggregate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Apply the one-law comparison uniformly over both sensor reports, all admissible tests and the two independent inner perturbations. -/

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

open Scope (Panel)
open Meet (PositiveScale)
open MeasureTheory NonGaussian

local notation "Ω" => SpinConfiguration 2
variable {T : Type} {l : Filter T} {a : T → ℝ} {S : T → ℕ}
    {ν : ProbabilityMeasure Ω} {η : ℝ}

def Local (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) (h : s ≤ N) (r d k : ℕ) (δ y ε : ℝ) : Prop :=
  ∀ {H V : Layers A}, Decays q (order d k) δ (y^3) H → Decays q (order d k) δ (y^3) V →
    ∀ {B F G : Word A (combine s m) → ℝ}, (∀ x, |B x| ≤ y) → (∀ x, |G x| ≤ 1) →
    Moment (table q hq (box (combine s m))) (order d k) ε (energy V (combine s m) - B) →
    Moment (table q hq (box (combine s m))) (order d k) ε (F-G) →
    Nest.Test q m s r (order d k) δ 1 F →
    Moment (table z hz (box N)) k (cost d*ε)
      (outer hc hq h H d B G - localValue hc hq d (H+V) F ∘ extract h)

set_option maxHeartbeats 800000 in
theorem localize (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose)
    (hy : PositiveScale l a) (hs : Panel l a S) (m L d n k : ℕ) (hL : 1 ≤ L) (hk : 2 ≤ k)
    (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x),
      Step ν hc q z η → ∀ {r}, Update.Clip.reach d*r ≤ S i →
      Local hc hq hz (show S i ≤ L*combine (S i) m from
        (le_combine _ _).trans (Nat.le_mul_of_pos_left _ hL)) r d k δ (a i) (a i^n) := by
  have ho : 2 ≤ order d k := hk.trans (le_max_left ..)
  have h₁ := energy_budget (A := A) hy (hs.combined hy m) ho hδ
  have h₂ := energy_budget (A := A) hy (((hs.combined hy m).multiple hy hL).combined hy m) ho hδ
  filter_upwards [hy.pos,hy.zero.eventually_le_const (by norm_num : (0:ℝ) < 1/4),h₁,h₂,
    Nest.aggregate (A := A) hν hη hy hs m L d n k (by omega) hδ 1]
    with i hi hu he hf ha q z K hc hq hz ht r hr H V hH hV B F G hB hG hv hg hF
  have hu' : a i^3 ≤ 1 := pow_le_one₀ hi.le (by linarith only [hu])
  exact side hc hq hz ht.push (by omega) hi (by linarith only [hu]) (by positivity)
    (hf hq ht.homogeneous hH) (he hq ht.homogeneous hV) hB hG hv hg
    (ha hc hq hz ht (hH.mono le_rfl le_rfl hu') (hV.mono le_rfl le_rfl hu')
      _ _ le_rfl hr hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common
end
