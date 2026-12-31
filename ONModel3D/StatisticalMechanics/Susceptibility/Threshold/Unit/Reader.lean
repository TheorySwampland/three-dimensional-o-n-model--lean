module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Identify
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Large

/-! The origin at any fixed positive multiple of the reference sphere.
Below one the inverse orbit is unique, and above one the forward
dilation of the reference vector gives the answer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction Planar.Scaling Planar.Scaling.Thermal
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (unit_one Eigen)
open Planar.Recovery.Layer.Match.Sphere (unit)
open NonGaussian (betaChi)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system primary_dimension)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open Angular.Lattice (DoubleAngle)
open Bond (Observable)
open Bond.Single (reciprocalScale)
open Bond.Single.Barrier.Compact (StrongOn)
open Bond.Single.Barrier.Compact.Variable (source)
open Dose.Leg (Geometry)
open Dose.Neutral.Replica (Square)
open Dose.Recovery (candidate)
open Wall.Read (space Realization)
open Wall.Read.Word.Variable (Reader)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {p : Ultrafilter ℕ} {ρ M e : ℝ}
    {v : Bond.Magnetic Q} {x : space Q (dimension f Q)}

theorem reader (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (ha : Compact.Input ν p u r X ρ M) (hx : Realization Q (dimension f Q) ρ v x)
    (hv : StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v)
    (he : Eigen (magneticExtension (normalizedKernel Q)) (dimension f Q) e x)
    (s : Spacing) :
    Reader ν hS f h.pos p sc s X (s.val^(-e) • x) := by
  have sys := primary_system hν hS hf hQ
  obtain ⟨Z,hZ,rfl,hR⟩ := Compact.inverse hν hS hf hQ h hk sc ha hx hv
  rcases le_total s.val 1 with hs|hs
  · have hr := hR s.val ⟨s.property,hs⟩
    rw [inverse_power sys.geometry hZ he ⟨s.property,hs⟩] at hr
    exact hr
  obtain ⟨y,hy⟩ := Compact.reader_large hν hS hf hQ h hk sc ha s hs
  have hu : Reader ν hS f h.pos p sc (Dilation.mesh (reciprocalScale s) s) X (Z 1) := by
    have hm : Dilation.mesh (reciprocalScale s) s = unit := Subtype.ext (inv_mul_cancel₀ s.property.ne')
    rw [hm]
    exact hR 1 unit_one
  have hi : (reciprocalScale s).val ≤ 1 := inv_le_one_of_one_le₀ hs
  have hh := Reader.flow hν sys.regular.products sys.geometry hi hy hu
  rw [he _ ⟨(reciprocalScale s).property,hi⟩] at hh
  change (s.val⁻¹)^e • Z 1 = y at hh
  rw [Real.inv_rpow s.property.le,← Real.rpow_neg s.property.le] at hh
  exact hh.symm ▸ hy

theorem read_at (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hρ : 0 < ρ) (hr : ρ < 3)
    (ha : Compact.Input ν p u r X ρ M)
    (hs : ∀ᶠ i in p, Scalar (X i))
    (hc : ∀ᶠ i in p, ∫ σ, X i σ ∂ν.toMeasure = 0)
    (hSign : ∀ᶠ i in p, ∀ B : DoubleAngle, Square B → Infrared.Moving.Copy.pair ν (X i) B ≤ 0)
    (g : Geometry (normalizedKernel Q) (dimension f Q))
    (sc : Scales Q (dimension f Q)) (s : Spacing) :
    Reader ν hS f h.pos p sc s X (s.val^(-candidate f Q) • epsilon g (candidate f Q)) := by
  obtain ⟨_,v,hx,hv⟩ := identify hν hS hf hQ h hk hρ hr ha hs hc hSign g
  obtain ⟨he,_,hf',_⟩ := Primary.standard hν hS hf hQ
  exact reader hν hS hf hQ h hk sc ha hx hv (epsilon_eigen g (one_pos.trans_le he) hf') s

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
