module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Product

/-! Combine the explicit derivative of the arriving letter with the registered leg, drift, seam and inner volume terms. Each coefficient acts on the same support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}
open Precision.Seed (Bare)
open Acceleration.Start (Channel damp_loss measurable_damp factor factor_one
  drop drop_bound includeCell includeCell_bound)
variable {η : Wide} {B K L : ℝ} {x y : ℝ → Space F v r {i}}

def direct (F : Frame κ) (r : ℝ) (i : Site) (hw : θ.val < χ.val) (hv : v ≤ u) :
    Space F v r {i} →L[ℝ] Space F u r {i} :=
  (includeCell F r hv (Finset.Subset.refl _)).comp (drop F v r {i} hw.le)

theorem direct_norm (hw : θ.val < χ.val) (hv : v ≤ u) :
    ‖direct F r i hw hv‖ ≤ 1 :=
  ((includeCell F r hv (Finset.Subset.refl {i})).opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (drop_bound hw.le)).trans (includeCell_bound ..))

variable (D : Bare F u r {i} η θ B) (hw : θ.val < χ.val) (hv : v ≤ u)

def response (x y : ℝ → Space F v r {i}) (t : ℝ) :=
  direct F r i hw hv (y t) + (∑' j, t^j • localStep D hw hv j) (x t)

def responseRate (θ χ : Wide) (B K L : ℝ) := L + 2*(factor B (χ.val-θ.val)*K)

def responseGerm (e : Germ K x) (g : Germ L y) :
    Germ (responseRate θ χ B K L) (response D hw hv x y) := by
  let q := g.linear (direct F r i hw hv) le_rfl (direct_norm hw hv)
  let he : Germ L (fun t => direct F r i hw hv (y t)) :=
    ⟨g.one,q.z,fun n => by simpa only [one_mul] using q.bound n,q.sum⟩
  let p := Germ.ofBound (factor_one D.one (sub_pos.mpr hw)) (localStep_norm D hw hv)
  exact he.add (p.apply e)

theorem response_coeff (e : Germ K x) (g : Germ L y) (n : ℕ) :
    (responseGerm D hw hv e g).z n =
      direct F r i hw hv (g.z n) +
        ∑ j ∈ _root_.Finset.HasAntidiagonal.antidiagonal n, localStep D hw hv j.1 (e.z j.2) := by
  rfl

theorem response_series (x y : ℝ → Space F v r {i}) :
    ∀ᶠ t in 𝓝 (0:ℝ), response D hw hv x y t =
      direct F r i hw hv (y t) + ∑' j, t^j • localStep D hw hv j (x t) := by
  let p := Germ.ofBound (factor_one D.one (sub_pos.mpr hw)) (localStep_norm D hw hv)
  filter_upwards [p.sum] with t ht
  have hh := ht.mapL (ContinuousLinearMap.apply ℝ (Space F u r {i}) (x t))
  refine congrArg (_ + ·) ?_
  exact hh.tsum_eq.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
