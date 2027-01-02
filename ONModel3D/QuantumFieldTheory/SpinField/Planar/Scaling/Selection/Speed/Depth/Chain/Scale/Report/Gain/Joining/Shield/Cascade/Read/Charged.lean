module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Read.Input

/-! Hold the outer layout fixed while taking the actual inner restart arbitrarily deep. Every selected coarse letter and the full price are evaluated in that same experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (PricesAt)
open Experiment.Reading (regroup)
open Physical.Window (region)
open scoped Classical Topology

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L R : Experiment.Layout m} {r : Experiment.Rows L B} {v : Experiment.Rows R B}
    {Z : Finset Site} {k : ℕ} {e : Experiment.Extends L R k}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

open Experiment (Pixels)

variable {T : Translation.Tilt (Word B m)} {τ δ D₀ : ℝ}
    (p : ℕ → Pixels B) (σ : SpinConfiguration 2) (h : T.Disk δ D₀)
    (ht : |τ| < δ) (s N : ℕ) (depth : ℕ → ℕ) (K : Rules B m)
    {P : Reference.Sensor (Field 2) B} {μ : FieldLaw 2}

local notation "L₀" => charts T s N
local notation "Λ" => areas p s depth T
local notation "w" => samples p σ h ht s N depth
local notation "v₀" => privateRows p σ h ht s N depth ρ.kernel K

set_option maxHeartbeats 1500000 in
theorem charged (hν : IsFreeBoundaryState betaChi ν)
    (t : Balance.Track B ρ J b G) (hp : T.base = (regroup P m).draw μ)
    (h₀ : ∀ x, Tendsto (fun i => (w i).moment ν ρ.kernel (L₀).leaf x)
      atTop (𝓝 (entries T.base (L₀).leaf x)))
    (A : Finset (L₀).Index) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (f : (↥A → B) → ℝ) :
    Tendsto (fun i => ∫ x, f (A.restrict (extract (L := region L₀ (Λ i)) b
        (((region L₀ (Λ i)).embedding (depth i)).project b x.2)))
      ∂((v₀ i).restart t (chartPrice h ht s N) (depth i) hν).weight.law)
      atTop (𝓝 (markedValue μ (regroup P m) ρ.kernel K (chartPrice h ht s N)
        (f ∘ stops A ha))) := by
  rw [hp] at h₀
  have hh := coarse_rows p σ h ht s N depth ρ.kernel K h₀
  apply (hh.stopped_quotient t (chartPrice h ht s N) ha f).congr'
  filter_upwards with i
  let a := (w i).restart ρ.kernel K
  exact (restart_projection hν t a.separate
    (e := (region L₀ (Λ i)).embedding (depth i))
    (r := (w i).raw ρ.kernel K) (v := v₀ i) ⟨a.copies,a.agrees⟩
    (chartPrice h ht s N) (Subset.refl _) (fun y => f (A.restrict y))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
