module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Vacuum

/-! Exterior preparations and their products with interior readings
have real representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Loop.Time.Light.Plane (nested nested_le Hilbert realize origin localNet)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Product.Reset
open Planar.Recovery.Plane.Arm.Law (root bits reference Words)
open Planar.Recovery.Plane.Arm.Collar (pairVector Reads predicted)
open Planar.Recovery.Plane.Hole (Reading)
open scoped Classical Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y : Set ℂ}

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "J" => Equator.Loop.Time.Light.Plane.realize hν v₀ τ
local notation "Ω" => Equator.Loop.Time.Light.Plane.origin hν v₀ τ

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk.Cone (Realizes Member)
open Positive.Disk.Split (Mask Column actual)
open Thermal.Exclusion.Detection.Positive (size)
open Scale (shell)

variable {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) (ht.mono_left hu)}

open Equator.Rigid.Special.Axis.Dilation.Reality
open scoped ComplexConjugate

local notation "Θ" => plane hν v₀ τ

theorem real_root (L : Ultrafilter Index) (hd : Disjoint X Y) :
    (limit layer L).act (Ultra.vector L (root a X Y hd)) = Ultra.vector L (root a X Y hd) := by
  refine (Equator.Rigid.Special.Axis.Dilation.Reality.limit_vector layer L _).trans ?_
  refine congrArg (Ultra.vector L) (Subtype.ext (funext fun p => PiLp.ext fun w => ?_))
  change conj (((root a X Y hd).val p).ofLp w) = ((root a X Y hd).val p).ofLp w
  rw [Law.root_apply,Complex.conj_ofReal]

theorem real_reading (c : ℕ → Reading) : push layer (Reading.multiplier c) = Reading.multiplier c := by
  refine Subtype.ext (funext fun p => ?_)
  let M := Matrix.diagonal fun x => ((c p.1).wave p x : ℂ)
  change (coords _).push (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Words p) M) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Words p) M
  rw [push_matrix]
  refine congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Words p)) ?_
  ext x y
  simp only [Matrix.map_apply,M,Matrix.diagonal_apply]
  split <;> simp

include r hν hS ha hl hn hu hW ht he

theorem read_fiber (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j)
    {D : Set ℂ} (ho : IsOpen D) (hne : D.Nonempty) {c : ℕ → Reading}
    (hc : c ∈ side ρ π G a U D) {x : Ultra.Space V Wave.Layer} (hx : x ∈ Set.range J)
    (hr : (limit layer V).act x = x) :
    ∃ y : P.E, J (j y) = Magnetic.op V c x := by
  obtain ⟨v,hv⟩ := Annulus.read_range r hν hS ha hl hn hu hW ht he ho hne hc hx
  have hfixed : (Θ).act v = v := by
    apply (J).injective
    change (limit layer V).act (J v) = J v
    rw [hv,Magnetic.op,limit_operator,real_reading,hr]
  obtain ⟨y,rfl⟩ := hj.onto v hfixed
  exact ⟨y,hv⟩

theorem outside_fiber (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j)
    (e : Annulus.Exhaustion ρ ν μ π G a X Y) {c : ℕ → Reading} (hc : c ∈ side ρ π G a U X) :
    ∃ x : P.E, J (j x) = Magnetic.op V c (Ultra.vector V (root a X Y e.disjoint)) :=
  read_fiber r hν hS ha hl hn hu hW ht he hj e.interior e.inhabited hc
    (Annulus.physical_root r hν hS ha hl hn hu hW ht he e) (real_root _ _)

theorem interior_fiber (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j)
    (e : Annulus.Exhaustion ρ ν μ π G a X Y) {c : ℕ → Reading} (hc : c ∈ side ρ π G a U Y)
    (x : P.E) : ∃ y : P.E, J (j y) = Magnetic.op V c (J (j x)) :=
  read_fiber r hν hS ha hl hn hu hW ht he hj e.exterior e.outside hc ⟨_,rfl⟩
    (show J ((Θ).act (j x)) = J (j x) from congrArg J (hj.fixed x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection
end
