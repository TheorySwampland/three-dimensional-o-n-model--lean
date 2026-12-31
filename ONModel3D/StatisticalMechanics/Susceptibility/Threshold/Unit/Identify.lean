module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Ground
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Neutral
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Sharp
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Column
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Source
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Highest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Positive

/-! The normalized prediction of a centered scalar reading at its record
radius. The two-copy sign is imposed on the original lattice observable,
before the inner prediction or the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction Planar.Scaling Planar.Scaling.Thermal
open Planar.Stress (magneticExtension)
open NonGaussian (betaChi)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system primary_dimension)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open Angular.Lattice (DoubleAngle)
open Bond (Observable)
open Bond.Single.Barrier.Compact (StrongOn)
open Bond.Single.Barrier.Compact.Variable (source)
open Dose.Leg (Geometry)
open Dose.Neutral.Replica (Square)
open Dose.Recovery (candidate)
open Infrared.Correlation (tick tick_unit)
open Wall.Read (space Realization)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {p : Ultrafilter ℕ} {ρ M : ℝ}

theorem identify (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (_hρ : 0 < ρ) (hr : ρ < 3)
    (ha : Compact.Input ν p u r X ρ M)
    (hs : ∀ᶠ i in p, Scalar (X i))
    (hc : ∀ᶠ i in p, ∫ σ, X i σ ∂ν.toMeasure = 0)
    (hSign : ∀ᶠ i in p, ∀ B : DoubleAngle, Square B → Infrared.Moving.Copy.pair ν (X i) B ≤ 0)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    candidate f Q ≤ ρ ∧ ∃ v : Bond.Magnetic Q,
      Realization Q (dimension f Q) ρ v (epsilon g (candidate f Q)) ∧
      StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v := by
  obtain ⟨v,V,hV,hv⟩ := Compact.moving hν hS hf hQ h hk ha
  have sc := (primary_dimension hν hS hf hQ).1
  obtain ⟨Z,hZ,hReader⟩ := Compact.dyadic hν hS hf hQ h hk sc ha hV hv
  obtain ⟨P,hΔ,_⟩ := Primary.angular hν hS hf hQ
  have sys := primary_system hν hS hf hQ
  have hp := sys.regular.products
  have hU (j : ℕ) := neutral hν hS hf hQ g h.pos hs hc
    (Compact.measures hν hS hf h hk hp ha (tick_unit j).2 (hReader j))
  obtain ⟨he,_,hfloor,hsector,hfull,hb,hP⟩ := Primary.standard hν hS hf hQ
  obtain ⟨_,hlevel⟩ := Primary.level hν hS hf hQ g
  have read (d : ℝ) (y : space Q (dimension f Q))
      (hy : Infrared.Wedge.Summit (magneticExtension (normalizedKernel Q))
        (dimension f Q) V tick Z d y) :=
    Primary.source hν hS hf hQ h hk sys.positive hSign g
      (Compact.reached hν hS hf h hk hp ha hReader hy.limit)
      (dyadic hν hS hf h hk ha hReader hy.limit)
  obtain ⟨hEig,_,hBase⟩ := Wall.Read.Word.Unit.normalize g hP hsector hfloor hfull hb he hr
    hlevel.nonzero (Primary.on_line hν hS hf hQ g) hZ hV.radial hU
    (fun d y hy hn hz => Angular.Response.Family.terminal (read d y hy) P hΔ hlevel.vacuum hn hz)
    (fun d y hy hn hz hl _ => Primary.column hν hS hf hQ P hΔ g hl hy.eigen hn hz
      (fun _ ht ht' a => (read d y hy).label_zero P hΔ ht ht' a))
  have heq := eq_epsilon g (one_pos.trans_le he) hfloor hlevel.nonzero hEig hV.radial hBase
  exact ⟨energy_le g hV.radial hEig hV.band,v,heq ▸ hV,hv⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
