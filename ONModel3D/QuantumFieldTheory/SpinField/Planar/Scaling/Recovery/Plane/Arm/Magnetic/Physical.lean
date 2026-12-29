module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic.Words
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic.Maximal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exterior

/-! The magnetic multipliers are maximal abelian on the physical space
as soon as one pair of windows splits the vacuum and the compressions of
functions outside one window are magnetic. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Magnetic

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Loop.Time
open Light.Plane (nested nested_le origin localNet Hilbert)
open Light.Recover (pullback)
open Recovery.Plane.Embedding (j)
open Diagonal (net)
open Intersection (closed applied ops)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

theorem of_split {X Y : Set ℂ} (hd : Disjoint X Y)
    (hX : IsOpen X) (nX : X.Nonempty) (bX : Bornology.IsBounded X)
    (hY : IsOpen Y) (nY : Y.Nonempty) (bY : Bornology.IsBounded Y)
    (hZ : ∀ f hf, Law.Outside V a X f → pullback P (Law.op V f hf) ∈ D₀)
    (hvac : Light.Ultra.vector V Light.Wave.state ∈
      closed (applied (ops V (side ρ π G a U Y)) (applied (ops V (side ρ π G a U X))
        {Light.Ultra.vector V (Law.root a X Y hd)}))) :
    Light.Symmetry.Magnetic Ω N J D₀ := by
  have cy {D : Set ℂ} (hD : IsOpen D) (nD : D.Nonempty) := Physical.cyclic hν hS ha hl hn hu hW ht he D hD nD
  let T := side ρ π G a U Y ∪ side ρ π G a U X
  have hred : ∀ b ∈ T, Scaling.Equator.Contact.Outer.Multiply.Reduces P D₀
      (Scaling.Equator.Contact.Outer.Multiply.Magnetic.op V b) := by
    rintro b (⟨hb, f, hf, hf', h⟩ | ⟨hb, f, hf, hf', h⟩)
    · exact Diagonal.exterior r hν hS ha hl hn hu hW ht he hY nY hb hf hf' h
    · exact Diagonal.exterior r hν hS ha hl hn hu hW ht he hX nX hb hf hf' h
  refine ⟨maximal P D₀ Diagonal.abelian (words V a X Y T) (fun _ => words_star) (fun _ => words_pull P D₀ hred
    (fun f hf ho => hZ f hf ?_)) (Light.Ultra.vector V (Law.root a X Y hd)) fun x => ?_,
    fun _ h => Diagonal.localize h, Diagonal.span r hν hS ha hl hn hu hW ht he⟩
  · exact ho.mono fun p hp x y h => hp x y (Hole.Assembly.agree.mpr fun i hi =>
      Hole.Assembly.agree.mp h i fun h' => hi (by rw [Law.bits_union]; exact Finset.mem_union_left _ h'))
  · exact words_total subset_union_left subset_union_right
      (Intersection.physical hν hW τ he hd hX bX hY bY (cy hX nX) (cy hY nY) hvac x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Magnetic
