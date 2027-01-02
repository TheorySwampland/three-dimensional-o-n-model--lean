module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Physical
import Mathlib.Tactic.Ring

/-! Use the physical expansion on the whole fine inner panel. The added test can depend on every site used by its finite energy. -/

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

open Update.Clip (order reach)
open WordJet (read)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p p' q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hp' : ∀ S x, 0 < entries p' S x} {hz : ∀ S x, 0 < entries z S x}
    {ε C y : ℝ} {I : ℕ} {h : s ≤ N}

open Chain.Scale.Report.Gain.Variation (predict)

omit [Nonempty A] in
theorem expansion (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
    (hy : 0 < y) (h : s ≤ N) (hr : combine s m ≤ N)
    (he : ∀ X : Word A N → ℝ, (∀ x, |X x| ≤ 1) →
      ReadsOn (fun i : ↥(box N) => i.val ∈ box (combine s m)) X →
      Moment (table z hz (box N)) I (y^((d:ℝ)/2))
        (predict hp (box_subset (le_combine N m)) (Meet.Terminal.support hc N) X -
          ∑ i ∈ range (d+1), Update.posterior hc hq N i H X)) :
    Source hc hp hq hz h H d I (Real.sqrt y) := by
  intro X hX
  have hv := he (X ∘ extract hr) (fun _ => hX _)
    (fun x y he => congrArg X (funext fun i => he ⟨i.val,box_subset hr i.property⟩ i.property))
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hy.le,show 1/(2:ℝ)*d = (d:ℝ)/2 by ring]
  refine hv.dom fun x => le_of_eq (congrArg abs ?_)
  rw [Pi.sub_apply,Finset.sum_apply,WordJet.read]
  exact congrArg₂ (· - ·) rfl (sum_congr rfl fun i _ =>
    (Update.posterior_coeff hc hq N i H (X ∘ extract hr) x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common
end
