module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope.Panel

/-! Every retained coefficient localizes uniformly on a slow inner panel with the requested power of accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest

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

open MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (grouped)
open Chain.Scale.Report.Gain.Carrier.Tier (duo)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η : ℝ} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

open Update.Clip (order reach)
open Meet (PositiveScale)
open Scope (Panel)

variable {I : Type} {l : Filter I} {y : I → ℝ} {S : I → ℕ}

theorem aggregate (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose)
    (hy : PositiveScale l y) (hs : Panel l y S) (m L d n k : ℕ) (hk : 0 < k)
    (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ a in l,
      ∀ {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H V : Layers A}, Step ν hc q z η → Decays q (order d k) δ D H →
        Decays q (order d k) δ D V → ∀ N (h : S a ≤ N), N ≤ L*combine (S a) m →
      ∀ {r} {F : Word A (combine (S a) m) → ℝ}, Update.Clip.reach d*r ≤ S a →
        Test q m (S a) r (order d k) δ D F →
      Moment (table z hz (box N)) k (y a^n)
        (fun x => WordJet.read d (response hc hq h H V F x) -
          localValue hc hq d (H+V) F (extract h x)) := by
  choose ρ hρ h using fun i => physical (A := A) hν hη L m i k hk hδ D
  have he := (eventually_all_finset (range (d+1))).mpr fun i _ =>
    ((hs.top hy).eventually (h i)).and (hs.decay hy (hρ i) (n+1))
  filter_upwards [he,hy.pos,Scope.pay hy (Meet.Taylor.slow_const hy ((d+1:ℕ):ℝ))
    (Nat.lt_succ_self n)] with a ha hp ht q z K hc hq hz H V hh hH hV N hn hN r F hr hF
  refine (sum_values hk (pow_nonneg hp.le (n+1)) ?_).mono ht
  intro i hi
  have hi' : input i k ≤ order d k :=
    (le_sup (f := fun i => input i k) hi).trans (le_max_right ..)
  obtain ⟨h₁,h₂⟩ := ha i hi
  exact (h₁ hc hq hz hh (hH.mono hi' le_rfl le_rfl) (hV.mono hi' le_rfl le_rfl)
    N hn hN (hF.cost hr hi)).mono h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest
end
