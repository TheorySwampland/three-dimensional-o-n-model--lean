module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion.Transport

/-! The first packet reading restores the support degree only after pushing the product of all frozen slots. The other argument may vary along the measured samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion

open Finset Filter Network Network.Flow MeasureTheory
open Shield.Frontier.Letter.Activation.Record (Reading divided continuation)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (tensor)
open scoped Classical Topology

variable {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {T : Reading W} {θ : Wide} {m n : ℕ} {t : ℝ} {l : Filter ℝ}

set_option maxHeartbeats 800000

variable {B : Fin n → Type} [∀ i, MeasurableSpace (B i)] (a : ∀ i, B i)
    {ψ : U × (∀ i, B i) → W} {β : U × (∀ i, B i) → ℝ}
    (hψ : Measurable ψ) (hβ : Measurable β) (h₁ : ∀ z, |β z| ≤ 1)
    {x : ℝ → ℕ → N U} {v : ℝ → ∀ i, N (B i)}
    {f : ℝ → Table.Map W} {y : ℝ → ℂ}

theorem restored
    (ho : ∀ᶠ t in l, ∀ j < m, x t j = 0)
    (hs : ∀ᶠ t in l, Summable fun j => ‖t^j • x t j‖)
    (he : ∀ᶠ t : ℝ in l, ∀ w : N W, continuation T θ w t = ↑(N.eval _ w (f t)))
    (hy : ∀ᶠ t : ℝ in l, y t = divided T θ (fun j => N.push ψ β hψ hβ zero_le_one h₁
      (N.product (x t j) (tensor a (v t)))) m t) :
    ∀ᶠ t : ℝ in l, (t:ℂ)^m * y t =
      ↑(N.eval _ (N.product (∑' j, t^j • x t j) (tensor a (v t)))
        (N.pull ψ β hψ hβ zero_le_one h₁ (f t))) := by
  filter_upwards [ho,hs,he,hy] with t ho' hs' he' hy'
  rw [hy']
  exact pushed hψ hβ h₁ _ ho' hs' he'

theorem empty_tensor (hn : n = 0) (b : ∀ i, N (B i)) :
    tensor a b = N.dirac a := by
  have he : b = fun i => N.dirac (a i) := funext fun i =>
    False.elim (by have hi := i.isLt; omega)
  rw [he,Acceleration.Support.tensor_dirac]

theorem no_slot (hn : n = 0) (b : ∀ i, N (B i)) (u : N U) (p : Table.Map (U × (∀ i, B i))) :
    N.eval _ (N.product u (tensor a b)) p = N.eval _ u
      (N.pre (fun z => (z,a)) (measurable_id.prodMk measurable_const) p) := by
  rw [empty_tensor a hn,N.eval_product]
  refine congrArg (N.eval _ u) (Table.ext fun z => ?_)
  rw [N.average_apply,N.eval_dirac,N.slice_apply,N.pre_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion
end
