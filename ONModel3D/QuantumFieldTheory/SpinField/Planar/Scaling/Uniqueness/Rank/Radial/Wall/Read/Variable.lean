module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Variable

/-! The same unit radial realization holds for an observable whose
support grows on the original lattice and shrinks in continuum units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Barrier.Compact (StrongOn)
open Barrier.Compact.Variable (Active source)
open Equator.Law (dimension)
open Equator.Rigid (Measured)

variable {r : ℕ → ℕ} {X : ℕ → Thermal.Bond.Observable} {ρ K M : ℝ}
    {p : Ultrafilter ℕ}

theorem moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K)
    (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) :
    ∃ v : Magnetic Q, ∃ V : space Q (dimension f Q), Realization Q (dimension f Q) ρ v V ∧
      StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v := by
  have hs := (hw.primary hν hS hf h.cluster).2.1
  obtain ⟨v,ho,hn,hv⟩ := Barrier.Compact.Variable.record hν hS hf h hk hs hρ hr hK hM ht hm ha
  obtain ⟨hi,hb⟩ := Dual.Variable.record hν hS hf hw h hk hK hM ht hm ha hv ho
  obtain ⟨V,hV⟩ := realize hν hS hf hw h.cluster ho hn hi hb hM.le
  exact ⟨v,V,hV,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
