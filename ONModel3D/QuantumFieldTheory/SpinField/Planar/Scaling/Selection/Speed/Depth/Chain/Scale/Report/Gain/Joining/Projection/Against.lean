module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Pair a localized raw score with a bounded observation of a
larger reported word. No regularity is required of this observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

variable {X : Type} [Fintype X] {u : Marginals X} {f : ∀ n, Word X n → ℝ}
    {n N a k L₀ : ℕ} {c C d D M : ℝ}

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S y, 0 < entries q S y} {b : X → A}

open Meet.Restart.Layer (translate)
open UniqueCFT.Report (Law)
open scoped RealInnerProductSpace

omit [Fintype A] [MeasurableSingletonClass A] in
theorem translate_flip (hh : Homogeneous q) (i : Site) (V W : Hilbert q) :
    ⟪translate hh (-i) V,W⟫ = ⟪V,translate hh i W⟫ := by
  let T : Hilbert q →ₗᵢ[ℝ] Hilbert q :=
    Lp.compMeasurePreservingₗᵢ ℝ (Reference.shift i) (Meet.Restart.Layer.shift_preserves hh i)
  have he : ⟪translate hh i (translate hh (-i) V),translate hh i W⟫ =
      ⟪translate hh (-i) V,W⟫ :=
    T.inner_map_map (translate hh (-i) V) W
  rw [← translate_apply_add,add_neg_cancel,Meet.Restart.Layer.translate_zero,
    ContinuousLinearMap.id_apply] at he
  exact he.symm

theorem predictor_pair {P : Law (Word X n)}
    (hp : Image P (Meet.Taylor.table q hq (box n)) (terminal b))
    (g : Word A n → ℝ) (F : Word X n → ℝ) :
    ⟪(Hilbert.tests q).expand (box n) g,predictor P b hq F⟫ =
      P.mean (fun x => g (terminal b x) * F x) := by
  rw [predictor,Contact.expand_pair]
  let t := terminal (N := n) b
  let h := poster P (Meet.Taylor.table q hq (box n)) t F
  change (Meet.Taylor.table q hq (box n)).mean (fun y => g y * h y) = _
  rw [← hp.mean,← expect_mean P t (fun x => g (t x) * F x)]
  have hg : Sees t (fun x => g (t x)) := fun _ _ he => congrArg g he
  refine congrArg P.mean (funext fun x => ?_)
  rw [expect_mul P hg F,hp.expect]

omit [Fintype X] in
theorem crop_back {i : Site} (hw : StatisticalMechanics.move i (box a) ⊆ box n)
    (hi : StatisticalMechanics.move (-i) (box n) ⊆ box N)
    (ha : a ≤ N) (x : Word X N) :
    crop hw (crop hi x) = project (box_subset ha) x := by
  funext z
  exact congrArg x (Subtype.ext (neg_add_cancel_left i z.val))

variable {i : Site}

theorem Tails.against (h : Tails u f M d D L₀)
    (hh : Homogeneous q) (hu : Coherent u)
    (hp : Image (u N) (Meet.Taylor.table q hq (box N)) (terminal b))
    (ha : L₀ ≤ a) (ha' : a ≤ N)
    (hw : StatisticalMechanics.move i (box a) ⊆ box n)
    (hi : StatisticalMechanics.move (-i) (box n) ⊆ box N)
    {g : Word A n → ℝ} (hg : ∀ y, |g y| = 1) :
    |(u n).mean (fun x => g (terminal b x) * f a (crop hw x)) -
      ⟪(Hilbert.tests q).expand (box n) g,translate hh i (prediction u b hq f N)⟫| ≤
      D * exp (-(d*a)) := by
  rw [← (hu hi).mean,← translate_flip,← expand_crop hh hi,prediction,predictor_pair hp,
    ← (u N).mean_sub]
  refine ((u N).abs_mean_le _).trans (le_trans ?_ (h.small a ha N ha'))
  refine (u N).mean_mono fun x => ?_
  change |g (terminal b (crop hi x)) * f a (crop hw (crop hi x)) -
    g (terminal b (crop hi x)) * f N x| ≤ _
  rw [crop_back hw hi ha',← mul_sub,abs_mul,hg,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
