module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Radial
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Truncation

/-! On a primary subsequence the unit reading is attained with its full
norm. Identifying the weak inner reader at one with this strong limit
also places it in the exact radial energy band of the history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Bond (State Observable Magnetic)
open Bond.Single.Barrier.Compact (StrongOn)
open Bond.Single.Barrier.Compact.Variable (source)
open Uniqueness Uniqueness.Rank.Radial.Wall
open Read (space Realization clock)
open Read.Word.Variable (Origin Reader)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system primary_dimension)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius Backward unit_one)
open Thermal.Infrared.Correlation (tick tick_unit)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {p : Ultrafilter ℕ} {X : ℕ → Observable} {ρ M : ℝ}
    {v : Magnetic Q} {x : space Q (dimension f Q)}

theorem moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (ha : Input ν p u r X ρ M) :
    ∃ v : Magnetic Q, ∃ V : space Q (dimension f Q), Realization Q (dimension f Q) ρ v V ∧
      StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v := by
  have sc := (primary_dimension hν hS hf hQ).1
  obtain ⟨v,ho,hn,hv⟩ := record hν hS hf h hk sc ha
  obtain ⟨Z,hZ,hr⟩ := backward hν hS hf hQ h hk sc ha
  obtain ⟨w,hw,hv',hn'⟩ := hr 1 unit_one
  have he : Read.back sc ⟨1,unit_one.1⟩ w = v := Origin.first hν hS h hk sc hw hv ho
  have hi := ha.inside hν hS hf h hk sc hw le_rfl
  rw [he] at hi hv' hn'
  exact ⟨v,Z 1,⟨ho,hi,hn,hn'.trans hn,hv',Z,hZ,rfl⟩,hv⟩

theorem inverse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (ha : Input ν p u r X ρ M) (hx : Realization Q (dimension f Q) ρ v x)
    (hv : StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v) :
    ∃ Z : ℝ → space Q (dimension f Q),
      Backward (magneticExtension (normalizedKernel Q)) (dimension f Q) ρ Z ∧ Z 1 = x ∧
      ∀ b : ℝ, ∀ hb : UnitRadius b, Reader ν hS f h.pos p sc ⟨b,hb.1⟩ X (Z b) := by
  obtain ⟨Z,hZ,hr⟩ := backward hν hS hf hQ h hk sc ha
  have sys := primary_system hν hS hf hQ
  exact ⟨Z,hZ,Reader.first hν hS h hk sys.regular.products sys.geometry (hr 1 unit_one) hx hv,hr⟩

theorem dyadic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (ha : Input ν p u r X ρ M) (hx : Realization Q (dimension f Q) ρ v x)
    (hv : StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v) :
    ∃ Z : ℕ → space Q (dimension f Q),
      Infrared.Wedge.Inverse (magneticExtension (normalizedKernel Q)) (dimension f Q) ρ ρ x tick Z ∧
      ∀ j, Reader ν hS f h.pos p sc (clock j) X (Z j) := by
  obtain ⟨Z,hZ,rfl,hR⟩ := inverse hν hS hf hQ h hk sc ha hx hv
  have sys := primary_system hν hS hf hQ
  exact ⟨_,Read.backward_dyadic sys.geometry.conformal sys.geometry.bounded (sys.finite ρ) hZ,
    fun j => hR _ (tick_unit j)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact
end
