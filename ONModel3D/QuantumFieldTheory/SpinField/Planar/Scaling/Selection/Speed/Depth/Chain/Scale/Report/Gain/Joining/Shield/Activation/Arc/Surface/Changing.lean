module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Multiplier

/-! Allow a moving scale factor at the input and a different one at each output. Only the product that actually weights the outgoing normal measure has to be analytic. -/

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
    {η a : Wide} {s t : ℝ}

variable {V : ℝ → Label I Z → Graph → ℝ} {k : Graph → ℝ}
    {R : ℝ → Table.Map (State I Z M n)}

open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Transfer (Values RootPair)
open Precision.Seed (Bare)

variable {κ' : Type} {G : Frame κ'} {u r c : ℝ} {X : Finset Site} {β γ : Wide}

open Residue (coeffApply)
variable (φ : Tile G u r X → State I Z M n) (hφ : Measurable φ)
    {b : ℝ → Table.Map (Tile G u r X)} {ℓ : ℝ → Tile G u r X → ℝ}
    {ρ σ ξ : ℝ → ℝ} {w : State I Z M n} {v : Fiber G u r X} {B : ℝ}
    {D : Bare G u r X γ η B} {L : ℝ → ℝ}

theorem Reads.time (h : Reads a R t k V)
    (hp : ∀ᶠ s in 𝓝 t, ∀ y : Tile G u r X, Slot.price G β.val y.2.val * b s y * k (φ y).2.val =
      Acceleration.Start.Transfer.amount c y.2.val * ℓ s y * charge a (φ y)) :
    ∀ᶠ s in 𝓝 t, ∀ y : Tile G u r X,
      Slot.price G β.val y.2.val * by_test φ hφ (b s) (R s) y =
        Acceleration.Start.Transfer.amount c y.2.val * exterior φ (ℓ s) V s y.1 y.2.val := by
  filter_upwards [h,hp] with s hs hp'
  have hv : Reads a (fun _ => R s) t k (fun _ => V s) := .of_forall fun _ => hs
  exact (hv.output φ (fun y => b s y) (ℓ s) hφ (Table.measurable (b s)) (norm_nonneg _)
    (fun y => by rw [← Real.norm_eq_abs]; exact Table.norm_eval_le (b s) y) hp').self_of_nhds

def weighted (t : ℝ) (ρ : ℝ → ℝ) (b : ℝ → Table.Map (Tile G u r X))
    (D : Bare G u r X γ η B) (β : Wide) (v : Fiber G u r X) :=
  coeffApply (coeff t (multiplier φ hφ ∘ (fun s => ρ s • b s))) (fun j => D.run β j v)

theorem weighted_answers (hβ : γ.val ≤ β.val) (hη : β.val ≤ η.val)
    (hb : AnalyticAt ℝ (fun s => ρ s • b s) t)
    (hi : ∀ᶠ s in 𝓝 t, charge a w * ρ s = σ s * Slot.price G β.val v.val)
    (hk : ∀ᶠ s in 𝓝 t, σ s * Acceleration.Start.Transfer.amount c v.val = k w.2.val * ξ s)
    (h : ∀ᶠ z : ℝ in 𝓝 0, RootPair D z β c v (by_test φ hφ (b (t+z)) (R (t+z))) (L (t+z))) :
    Answers (weighted φ hφ t ρ b D β v) R (charge a w) (k w.2.val) t
      (fun s => ξ s * L s) := by
  have ht : Tendsto (fun z : ℝ => t+z) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using! ((continuous_const (y := t)).add continuous_id).tendsto 0
  refine Answers.moving (((multiplier φ hφ).analyticAt _).comp hb)
    (row_summable (zero_le_one.trans D.one) (fun j => D.cost β hβ hη j v)) ?_
  filter_upwards [h,ht.eventually hi,ht.eventually hk] with z hz hi' hk'
  unfold RootPair at hz
  have hv := hz.mul_left (σ (t+z))
  rw [← mul_assoc,hk',mul_assoc] at hv
  refine hv.congr_fun fun j => ?_
  simp only [Function.comp_apply,map_smul,_root_.smul_apply,smul_eq_mul,multiplier_apply,
    by_table_value]
  rw [mul_left_comm (σ (t+z)),← mul_assoc (σ (t+z)),← hi',mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
