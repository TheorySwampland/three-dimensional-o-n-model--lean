module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Classes

/-! Read all bounded magnetic tests through the same lattice multiplier. The constant test recovers the original closed program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (actual)

variable {s : Shape} {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

open QFTInfra.Foundation (Point)
open Eliminate.Wall (channel)
open scoped Ring
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (views project bounded_project)
variable {O : Set (Point 2)} {z : Spacing → Spacing}
    {hν : IsFreeBoundaryState betaChi ν} {D K L T : ℝ} {x : Data s}
    {i : Option (Chain s)} {h : Fits R T A B x}

abbrev Sight (O : Set (Point 2)) :=
  {Y : Field 2 → ℝ // Y ∈ views O ∧ ∀ ω, |Y ω| ≤ 1}

def clear (O : Set (Point 2)) : Sight O := by
  let : MeasurableSpace (Field 2) := info O
  exact ⟨fun _ => 1,⟨continuous_const,measurable_const,1,fun _ => abs_one.le⟩,fun _ => abs_one.le⟩

theorem Series.sense (hs : Series hν e F G h K L D q) (hS : IsRawField S)
    (z : Spacing → Spacing) (hK : 1 ≤ K) (g : Place R A B x i O) :
    ∃ Z : Observable, IsBoundedObservable Z ∧ (∀ σ, |Z σ| ≤ K^endpoints s * expense κ L^marks s) ∧
      (∫ σ, Z σ ∂ν.toMeasure) = Tree.value hν e F G h ∧
      ∀ Y : Sight O, |∫ σ, Z σ * project S z (spacing T) Y.val σ ∂ν.toMeasure| ≤
        D^endpoints s * q^marks s := by
  let : Nonempty (Sight O) := ⟨clear O⟩
  let v := fun Y : Sight O => project S z (spacing T) Y.val
  have hv (Y : Sight O) : IsBoundedObservable (v Y) := bounded_project hS z _ Y.property.1
  have hl (Y : Sight O) : DependsOn (v Y) (Stress.position (spacing T) ⁻¹' O) :=
    local_lattice hS z _ Y.property.1.2.1
  have hb (Y : Sight O) (σ : SpinConfiguration 2) : |v Y σ| ≤ 1 := Y.property.2 _
  obtain ⟨Z,hm,hZ,he⟩ := scalar hν e F G h hv hl g hb hK hs.leg_bound hs.treatment
  refine ⟨Z,⟨hm,_,fun σ => (Real.norm_eq_abs _).trans_le (hZ σ)⟩,hZ,?_,fun Y => ?_⟩
  · have ht := he (clear O)
    rw [install_one hν e F G h g (v := v (clear O)) (hv _).1 (hb _) (hl _) (fun _ => rfl)] at ht
    simpa only [show v (clear O) = fun _ => 1 from rfl,mul_one] using ht.symm
  · change |∫ σ, Z σ * v Y σ ∂ν.toMeasure| ≤ _
    rw [← he]
    exact hs.estimate _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
