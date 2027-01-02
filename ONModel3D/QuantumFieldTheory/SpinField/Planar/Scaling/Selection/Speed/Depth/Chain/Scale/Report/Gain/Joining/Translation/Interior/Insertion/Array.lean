module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion.Mount

/-! Sum over the exact set of already assigned letters. The complement supplies the moving frozen graph for each branch. -/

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

variable {J : Type} [Fintype J] {B : J → Type} [∀ i, MeasurableSpace (B i)]
    {ψ : ∀ i, U × B i → W} {β : ∀ i, U × B i → ℝ}
    (hψ : ∀ i, Measurable (ψ i)) (hβ : ∀ i, Measurable (β i))
    (h₁ : ∀ i z, |β i z| ≤ 1)
    {v : ∀ i, ℝ → N (B i)} {f : ℝ → Table.Map W} {x : ℝ → ℕ → N U}
    {y : ℝ → ℂ}

def batch (v : ∀ i, N (B i)) : N U →L[ℝ] N W :=
  ∑ i, insert (hψ i) (hβ i) (h₁ i) (v i)

def table (v : ∀ i, ℝ → N (B i)) (f : ℝ → Table.Map W) (t : ℝ) : Table.Map U :=
  ∑ i, mounted (hψ i) (hβ i) (h₁ i) (v i t) (f t)

theorem table_eval (v : ∀ i, ℝ → N (B i)) (f : ℝ → Table.Map W) (t : ℝ) (x : N U) :
    N.eval _ (batch hψ hβ h₁ (fun i => v i t) x) (f t) =
      N.eval _ x (table hψ hβ h₁ v f t) := by
  simp only [batch,table,_root_.sum_apply,map_sum,mounted_eval]

theorem table_continuous (hv : ∀ i, ContinuousAt (v i) 0) (hf : ContinuousAt f 0) :
    ContinuousAt (table hψ hβ h₁ v f) 0 :=
  tendsto_finsetSum univ fun i _ =>
    (mounted_continuous (hψ i) (hβ i) (h₁ i) (hv i) hf).tendsto

theorem table_real (hf : AnalyticAt ℝ f 0)
    (hT : ∀ j, T θ j = Shield.Frontier.Letter.Activation.Record.Arc.coeff 0 f j)
    (hℓ : l ≤ 𝓝 0)
    (ho : ∀ᶠ t in l, ∀ j < m, x t j = 0)
    (hs : ∀ᶠ t in l, Summable fun j => ‖t^j • x t j‖)
    (hy : ∀ᶠ t : ℝ in l, y t = divided T θ
      (fun j => batch hψ hβ h₁ (fun i => v i t) (x t j)) m t) :
    ∀ᶠ t : ℝ in l, (t:ℂ)^m * y t =
      ↑(N.eval _ (∑' j, t^j • x t j) (table hψ hβ h₁ v f t)) := by
  have he := Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.sums hf hT
  filter_upwards [ho,hs,he.filter_mono hℓ,hy] with t ht hs' he' hy'
  rw [hy',transport _ ht hs' (fun _ => he' _),table_eval]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion
end
