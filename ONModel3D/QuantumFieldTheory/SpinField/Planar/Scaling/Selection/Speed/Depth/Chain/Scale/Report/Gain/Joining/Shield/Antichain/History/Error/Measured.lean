module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Error.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Apply the measured comparison at the common physical vacuum and the same nonzero parameter used for the stopped transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

open Precision (Layer remaining schedule)
open Physical.Stationary.Measured (Resolved)
open Initial (cap)
open Real (exp)
variable {D h w : ℕ} {y r B b a χ C δ x z z₀ : ℝ}

open Turn
open Turn.Draw (Marked)
open Precision.Partition (Objects Region payment)
open Translation.Packet (capacity packets)
variable {E : ℕ → Objects} {cost : ℕ → Finset Site → ℝ} {H : ℝ}
    {P : ℕ → Register Site → ℝ → ℝ → Prop}
    {R : Register Site} {v : ℕ → ℝ}
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log)
open Translation.Packet (allowance)
variable {q K : ℝ} {M : ℕ} {G : ℕ → Finset Site → ℝ → ℝ → Prop}

open Network Network.Flow MeasureTheory
open UniqueCFT.Report (Law)
open Activation (Record)
open Activation.Record (Reading series charge ceiling vacuum)
open Letter.Period.Magnetic.Placement (empty)
open Physical.Stationary.Measured (Evaluated)
variable {Ω I Y α V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    [Fintype I] [DecidableEq I] [Fintype Y] {μ : Measure Ω}
    {F : Frame α} {η θ : Wide} {A₀ c t κ x₀ : ℝ} {X : Finset Site}
    {Q : Ω → I → Law Y} {f : (I → Y) → ℝ}
    {Z : Record F V η θ A₀ X} {T : Reading V} {u : V}

theorem Carried.measured_test (h₀ : Carried A H E (envelope m M q K) h B G)
    (hc : Cluster L ℓ N A l) (hn : (names L ℓ l A).card ≤ n)
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hB : 0 ≤ B)
    (hs : ∀ j < h, ∀ X ∈ E j, Precision.Count.Connected H X)
    (hq : 0 < q) (ha : Precision.Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hK : 0 ≤ K) (hb : 2 ≤ (width m:ℝ)) (hM : 0 < M)
    (h₁ : G 0 ∅ x₀ z₀) (hy : 1 ≤ y) (hr : 0 ≤ r) (ht : y*r ≤ 1)
    (hp : B ≤ 4*(cap (ceiling θ) r n * a^χ)) (hf : 2*w*(Translation.Packet.allowance m H*K) ≤ r)
    (hχ : χ = Pairing.exponent F η c) (htest : Z.Decoupled T c μ Q f ∨ Z.Test T c μ Q f)
    (hu : Z.used u = 0) (hgraph : Z.graph u = empty) (hX : X.card ≤ n)
    (ht₀ : 2*charge A₀ κ η θ*|t| ≤ r)
    (hfirst : y * |x-x₀| ≤ a^χ) (hval : 0 ≤ a)
    (hlast : y * |z₀-series T θ (vacuum θ u) t| ≤ B * exp (y*r*n)) :
    Evaluated μ Q f x a κ χ (ceiling θ) r y D n := by
  refine ⟨α,V,inferInstance,F,η,θ,A₀,c,t,X,Z,T,u,hχ,rfl,htest,hu,hgraph,hX,ht₀,?_⟩
  have he : 1 ≤ cap (ceiling θ) r n := by
    rw [cap,Activation.Record.ceiling]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp θ.nonneg))
      (Real.one_le_exp (by positivity))
  exact resolved_between hy hr hB hp
    (hfirst.trans (le_mul_of_one_le_left (Real.rpow_nonneg hval _) he))
    (h₀.deviation hc hn hH hw hB hs hq ha hK hb hM h₁ hy ht hf) hlast

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
