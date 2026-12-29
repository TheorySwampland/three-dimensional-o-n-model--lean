module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Variable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Reached
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! An active moving lattice observable gives a unit wall value and a
nonzero highest radial component with its actual words and wall cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic Observable)
open Thermal.Bond.Single.Barrier.Compact (StrongOn)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Infrared hiding Observable
open Thermal.Infrared.Correlation (tick)
open Equator.Law (dimension)
open Equator.Rigid (Growth Measured normalized_regular normalizedKernel)
open Stress (magneticExtension)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {p : Ultrafilter ℕ} {ρ K M : ℝ}

theorem summit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3)
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) :
    ∃ v : Magnetic Q, ∃ x : space Q (dimension f Q),
      Realization Q (dimension f Q) ρ v x ∧
      StrongOn hS f h.pos p (fun i => Thermal.Bond.Single.Barrier.Compact.Variable.source ν (u i) (X i)) v ∧
      ∃ Z : ℕ → space Q (dimension f Q),
        Wedge.Inverse (magneticExtension (normalizedKernel Q)) (dimension f Q) ρ ρ x tick Z ∧
        ∃ d ≤ ρ, ∃ y : space Q (dimension f Q),
          Wedge.Summit (magneticExtension (normalizedKernel Q)) (dimension f Q) x tick Z d y ∧
          Reached ν hS f Q h.pos X p d y ∧
          ∃ B > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in p,
            (tick j)^d * ‖innerWall ν (clock j) (u i) (X i)‖ ≤ B := by
  obtain ⟨v,x,hx,hv⟩ := moving hν hS hf hw h hk hρ hr hK hM ht hm ha
  have hs := (hw.primary hν hS hf h.cluster).2.1
  obtain ⟨Z,hZ,hR⟩ := dyadic hν hS hf hw h hk hs hK hM ht hm ha hx hv
  have hg := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  obtain ⟨d,hd,y,hy⟩ := hZ.summit hg.conformal hg.bounded
    (norm_ne_zero_iff.mp (hx.radial.trans_ne one_ne_zero))
  obtain ⟨_,hg'⟩ := Growth.of_twist hν Current.bounded_twist
  have hp := (normalized_regular hν hS hf h.cluster (hg'.unit hν hS hf h.cluster)).1.products
  exact ⟨v,x,hx,hv,Z,hZ,d,hd,y,hy,
    reached hν hS hf h hk hp hK hM ht hm ha hR hy.limit,
    Sharp.dyadic hν hS hf h hk hρ hr hK hM ht hm ha hR hy.limit⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable
end
