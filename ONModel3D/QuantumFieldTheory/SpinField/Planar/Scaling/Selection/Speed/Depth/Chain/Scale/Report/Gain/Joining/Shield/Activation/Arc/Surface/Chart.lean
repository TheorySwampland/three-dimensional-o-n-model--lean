module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Transport

/-! Transfer between the original Euclidean register and the spherical register. The scalar multiplier is separate from the ratio of graph prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Real (exp)
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η : Wide} {s t : ℝ}

variable {V : ℝ → Label I Z → Graph → ℝ} {k : Graph → ℝ}
    {R : ℝ → Table.Map (State I Z M n)}

variable {κ' : Type} {G : Frame κ'} {u r : ℝ} {X : Finset Site}
variable (φ : Label.State I Z G u r X → State I Z M n) (d : Label.State I Z G u r X → ℝ) (a θ : Wide)

def ratio (w : Label.State I Z G u r X) : ℝ := d w * charge a (φ w) / Slot.price G θ.val w.2.val

variable (hφ : Measurable φ) (hd : Measurable d)
    (hc : ∀ w, |Surface.ratio φ d a θ w| ≤ 1)

include hφ hd in
theorem ratio_measurable : Measurable (ratio φ d a θ) :=
  (hd.mul ((charge_measurable _).comp hφ)).div
    ((Slot.measurable_price G _).comp (measurable_subtypeVal.comp measurable_snd))

theorem ratio_eq (w : Label.State I Z G u r X) :
    Slot.price G θ.val w.2.val * ratio φ d a θ w = d w * charge a (φ w) :=
  mul_div_cancel₀ _ (Slot.price_pos ..).ne'

def test : Table.Map (State I Z M n) →L[ℝ] Table.Map (Label.State I Z G u r X) :=
  N.pull φ (ratio φ d a θ) hφ (ratio_measurable φ d a θ hφ hd) zero_le_one hc

def map : N (Label.State I Z G u r X) →L[ℝ] N (State I Z M n) :=
  N.push φ (ratio φ d a θ) hφ (ratio_measurable φ d a θ hφ hd) zero_le_one hc

theorem test_bound : ‖test φ d a θ hφ hd hc‖ ≤ 1 :=
  N.norm_pull_le _ _ _ _ _ _

theorem map_bound : ‖map φ d a θ hφ hd hc‖ ≤ 1 :=
  N.norm_push_le _ _ _ _ _ _

theorem evaluate (y : N (Label.State I Z G u r X)) (P : Table.Map (State I Z M n)) :
    N.eval _ (map φ d a θ hφ hd hc y) P = N.eval _ y (test φ d a θ hφ hd hc P) := rfl

theorem Reads.test (h : Reads a R t k V) :
    ∀ᶠ s in 𝓝 t, ∀ w : Label.State I Z G u r X, Slot.price G θ.val w.2.val * test φ d a θ hφ hd hc (R s) w =
      d w * (k (φ w).2.val * V s (φ w).1 (φ w).2.val) := by
  filter_upwards [h] with s hs w
  change Slot.price G θ.val w.2.val * (ratio φ d a θ w * R s (φ w)) = _
  rw [← mul_assoc,ratio_eq,mul_assoc,hs]

theorem test_analytic (hr : AnalyticAt ℝ R t) :
    AnalyticAt ℝ (test φ d a θ hφ hd hc ∘ R) t :=
  ((test φ d a θ hφ hd hc).analyticAt _).comp hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
