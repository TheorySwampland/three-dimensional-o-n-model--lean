module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Unit

/-! A moving tuple of untouched letters and frozen slots acts as a continuous table on the active row. -/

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

variable {ψ : U × V → W} {β : U × V → ℝ}
    (hψ : Measurable ψ) (hβ : Measurable β) (h₁ : ∀ z, |β z| ≤ 1)
    {v : ℝ → N V} {f : ℝ → Table.Map W} {x : ℝ → ℕ → N U}
    {y : ℝ → ℂ}

def insert (hψ : Measurable ψ) (hβ : Measurable β) (h₁ : ∀ z, |β z| ≤ 1)
    (v : N V) : N U →L[ℝ] N W :=
  (N.push ψ β hψ hβ zero_le_one h₁).comp (N.product.flip v)

def pairing (U V : Type) [MeasurableSpace U] [MeasurableSpace V] :
    N V →L[ℝ] Table.Map (U × V) →L[ℝ] Table.Map U :=
  LinearMap.mkContinuous
    { toFun := N.average
      map_add' := fun μ ν => ContinuousLinearMap.ext fun f => Table.ext fun x => by
        change N.eval V (μ+ν) (N.slice x f) = N.eval V μ (N.slice x f) + N.eval V ν (N.slice x f)
        rw [map_add,_root_.add_apply]
      map_smul' := fun c μ => ContinuousLinearMap.ext fun f => Table.ext fun x => by
        change N.eval V (c • μ) (N.slice x f) = c • N.eval V μ (N.slice x f)
        rw [map_smul,_root_.smul_apply] }
    1 fun μ => (N.norm_average_le μ U).trans_eq (one_mul _).symm

def mounted (v : N V) (f : Table.Map W) : Table.Map U :=
  pairing U V v (N.pull ψ β hψ hβ zero_le_one h₁ f)

theorem mounted_eval (v : N V) (f : Table.Map W) (x : N U) :
    N.eval _ (insert hψ hβ h₁ v x) f = N.eval _ x (mounted hψ hβ h₁ v f) := rfl

theorem mounted_continuous (hv : ContinuousAt v 0) (hf : ContinuousAt f 0) :
    ContinuousAt (fun t => mounted hψ hβ h₁ (v t) (f t)) 0 := by
  have h := ((pairing U V).continuous.continuousAt).comp hv
  exact h.clm_apply ((N.pull ψ β hψ hβ zero_le_one h₁).continuous.continuousAt.comp hf)

theorem mounted_real (hf : AnalyticAt ℝ f 0)
    (hT : ∀ j, T θ j = Shield.Frontier.Letter.Activation.Record.Arc.coeff 0 f j)
    (hℓ : l ≤ 𝓝 0)
    (ho : ∀ᶠ t in l, ∀ j < m, x t j = 0)
    (hs : ∀ᶠ t in l, Summable fun j => ‖t^j • x t j‖)
    (hy : ∀ᶠ t : ℝ in l, y t = divided T θ
      (fun j => insert hψ hβ h₁ (v t) (x t j)) m t) :
    ∀ᶠ t : ℝ in l, (t:ℂ)^m * y t =
      ↑(N.eval _ (∑' j, t^j • x t j) (mounted hψ hβ h₁ (v t) (f t))) := by
  have he := Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.sums hf hT
  filter_upwards [ho,hs,he.filter_mono hℓ,hy] with t ht hs' he' hy'
  rw [hy',transport _ ht hs' (fun _ => he' _),mounted_eval]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion
end
