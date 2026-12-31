module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Route

/-! An accepted finite run certifies each grouped sensor used before the
price layer. The iterated sensor is identified by its exact conditional law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Finset MeasureTheory Reference Carrier
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (one grouped combine extent power)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m n L : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : Tier.Route B (Word B m)}
    {κ η : ℝ}

structure ValidRun (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : Tier.Route B (Word B m))
    (κ η : ℝ) (n : ℕ) (p : Letters B) (P : Sensor B 0 L) : Prop where
  base : Reported ν p P κ η
  zero : r.Valid (grouped P m) η
  step : ∀ i < n, r.Valid (grouped
    (Recovery.Layer.Band.Tree.iterate (fun _ => r.kernel) P i).output m) η

private theorem agrees {M : ℕ} {P : Sensor B 0 L} {Q : Sensor B 0 M}
    (e : L = M) (h : P.read = Q.read)
    (hv : r.Valid (grouped P m) η) : r.Valid (grouped Q m) η := by
  subst M
  have he : P = Q := by
    rcases P with ⟨x,_,_⟩
    rcases Q with ⟨y,_,_⟩
    change x = y at h
    subst y
    rfl
  exact he ▸ hv

theorem valid_run {ℓ : ℕ → ℕ} {p : Letters B}
    (P : ∀ i, Sensor B 0 (ℓ i)) (hr : Reported ν p (P 0) κ η)
    (hℓ : ∀ i, ℓ (i+1) = combine m (ℓ i))
    (he : ∀ i < n, ∀ σ, (P (i+1)).read σ = (one (P i) m (fun _ => r.kernel)).output.read σ)
    (hv : ∀ i ≤ n, r.Valid (grouped (P i) m) η) :
    ValidRun ν r κ η n p (P 0) := by
  refine ⟨hr,hv 0 (Nat.zero_le _),?_⟩
  intro i hi
  exact agrees (Spin.family_radius hℓ i) (funext (Spin.family_read he hi)) (hv _ hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
