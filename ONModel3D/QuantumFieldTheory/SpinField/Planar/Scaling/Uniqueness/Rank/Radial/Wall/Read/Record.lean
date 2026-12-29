module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Collar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! An original lattice record has a unit radial representative of the
same degree. Its magnetic value is the strong limit on the original
probability spaces and belongs to both sides of the sphere. -/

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

open Thermal.Bond (direction)
open Barrier.Compact (StrongOn Retained)
open Equator.Rigid (Measured Growth normalized_regular)
open Equator.Law (dimension)
open Planar.Recovery.Layer.Match.Sphere (Positive unit)
open Planar.Recovery.Strong.Magnetic (info)
open Stress.Insertion.Radial (Band)

variable {v : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ}

structure Realization (Q : FieldLaw 2) (Δ ρ : ℝ) (v : Magnetic Q) (V : space Q Δ) : Prop where
  wall : Germ 1 v
  inside : AEStronglyMeasurable[info interior] v Q.toMeasure
  norm : ‖v‖ = 1
  radial : ‖V‖ = 1
  represents : ∀ hm : Collision.HasProducts (normalizedLaw Q), Represents Q Δ v V hm
  band : V ∈ Band (magneticExtension (normalizedKernel Q)) Δ ρ

theorem realize (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (ho : Germ 1 v) (hn : ‖v‖ = 1)
    (hi : AEStronglyMeasurable[info interior] v Q.toMeasure)
    (hb : Dual.Bounded Q (dimension f Q) ρ K v) (hK : 0 ≤ K) :
    ∃ V : space Q (dimension f Q), Realization Q (dimension f Q) ρ v V := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hs := (hw.primary hν hS hf hQ).2.1
  have hu := hg.unit hν hS hf hQ
  have hpos : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hu)
  have hreg := (normalized_regular hν hS hf hQ hu).1
  have hk := hg.normalized_moments hν hS hf hQ hs
  have hc := conformal hν hS hf hw hQ
  have hp : Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf hQ hc
  have hgeom := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw hQ).1
  obtain ⟨V,hV,hV'⟩ := represent hpos hreg hk hc hp hgeom hi (exterior_prediction ho)
  exact ⟨V,ho,hi,hn,hV'.trans hn,fun _ => hV,hV.band hreg.products hk hgeom hb hK⟩

theorem record (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K)
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i)) :
    ∃ v : Magnetic Q, ∃ V : space Q (dimension f Q), Realization Q (dimension f Q) ρ v V ∧
      StrongOn hS f h.pos p (fun i => direction ν (Thermal.Bond.width 1 (u i)) 0) v := by
  have ht := h.strict.tendsto_atTop
  have hs := (hw.primary hν hS hf h.cluster).2.1
  obtain ⟨v,_,hn,hv⟩ := Barrier.Compact.record hν hS hf ht h.limit.1 hk hs hρ hr hK hm
  obtain ⟨C,_,hc⟩ := History.Moment.fourth hν hρ hr hK
  have ht' := ht.mono_left hk
  have hcut := Barrier.Compact.truncate (ν := ν) (C := C) ht'
    ((hm.and (ht'.eventually hc)).mono fun _ hi => hi.2 hi.1.1 hi.1.2)
  have ho := Barrier.Compact.germ (v := v) hν hS hf h hk hs hcut
    (by simpa only [Barrier.Compact.shell_direction] using hv)
  have hi := Dual.inside (s := unit) hν hS hf h hk hs hv ho le_rfl
    (Dual.relative hν ht' hm (by norm_num [unit]) (by norm_num [unit]))
  have hb := Dual.record hν hS hf hw h hk hv hm hK
  obtain ⟨V,hV⟩ := realize hν hS hf hw h.cluster ho hn hi hb hK.le
  exact ⟨v,V,hV,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
