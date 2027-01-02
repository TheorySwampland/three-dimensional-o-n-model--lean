module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Read.Projection

/-! The joint readout of every stopped node converges on the same denominator as the unmarked trial. -/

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

variable {ι : Type} {l : Filter ι} {W : ι → Finset Site}
    {u : ∀ i, Experiment.Rows (region L (W i)) B}
    {A : Finset L.Index} {K : Rules B m} {μ : FieldLaw 2} {P : Reference.Sensor (Field 2) B}

theorem Converges.stopped_quotient
    (h : Converges ν ρ.kernel l L W u (entries ((regroup P m).draw μ) L.leaf)
      (fun z => topRule ρ.kernel K z.val))
    (t : Balance.Track B ρ J b G) (p : PricesAt B m L.leaf)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (f : (↥A → B) → ℝ) :
    Tendsto (fun i =>
      Window.draw ν t (u i) ((fun y => rawCost p (Subset.refl _) y * f (A.restrict y)) ∘
        extract (L := region L (W i)) b) /
      Window.draw ν t (u i) (rawCost p (Subset.refl _) ∘ extract (L := region L (W i)) b))
      l (𝓝 (markedValue μ (regroup P m) ρ.kernel K p (f ∘ stops A ha))) := by
  have hp := sensor_pos (regroup P m) μ L.leaf
  let H : ↥L.nodes → Word B m → Law B := fun z => topRule ρ.kernel K z.val
  have hd := value_pos (L := L) H hp (u := rawCost p (Subset.refl _))
    (fun y => prod_pos fun z _ =>
      lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (p.bounds z _).1)
  rw [markedValue,← marked_eq,← marked_eq]
  simp only [stop_eq ha,mul_one,Function.comp_apply]
  exact (h.draw t _).div (h.draw t _) hd.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
