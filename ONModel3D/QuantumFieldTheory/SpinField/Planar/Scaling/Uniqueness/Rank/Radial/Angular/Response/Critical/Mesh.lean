module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Board.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Trace

/-! The critical angular table at each fixed wall radius uses the
original lattice points with the cylindrical normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Interaction hiding radius
open Stress.Geometry Stress.Insertion.Radial Stress.Insertion.Radial.Buffer
open Stress.Shear.Net.Quadrature (tile)
open Thermal.Dose.Leg (Geometry)
open Thermal.Infrared.Moving (scaledMesh scaledUnit beat)
open Thermal.Infrared.Moving.Kelvin
open Wall.Read (gain clock)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open NonGaussian (betaChi)
open scoped Topology

namespace Critical

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {n : ℕ}

def spacing (hu : ∀ i, 0 < u i) (r : ℕ × ℕ) : Spacing :=
  scaledMesh (beat (r.1+2)) (reciprocal (u r.2) (hu r.2))

def amplitude (ν : Thermal.Bond.State) (S : LatticeFamily) (f : RealTest)
    (Q : FieldLaw 2) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i) (r : ℕ × ℕ) : Spacing :=
  scaledUnit (dimension f Q) (beat (r.1+2))
    (Wall.Read.Word.scale ν S f Q hh (reciprocal (u r.2) (hu r.2)))

theorem tile_scaled (s a : Spacing) (z : Point 2) :
    tile (scaledMesh s a) z = tile a (s.val • z) := by
  funext j
  change ⌊z j / (a.val / s.val)⌋ = ⌊(s.val * z j) / a.val⌋
  congr 1
  field_simp [s.property.ne',a.property.ne']

theorem interval (j : ℕ) : (beat (j+2)).val = (clock j).val/4 := by
  change Thermal.Infrared.Correlation.tick (j+2) = Thermal.Infrared.Correlation.tick j/4
  rw [Thermal.Infrared.Correlation.tick_add]
  norm_num [Thermal.Infrared.Correlation.tick]
  ring

theorem spacing_zero (h : Realizes ν S f u Q) (j : ℕ) :
    Vanishing (fun i => spacing h.pos (j,i)) := by
  change Tendsto (fun i => (reciprocal (u i) (h.pos i)).val / (beat (j+2)).val) atTop (𝓝 0)
  simpa only [zero_div] using
    (vanishing_reciprocal h.strict h.pos).div_const (beat (j+2)).val

theorem scale_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q) :
    ∃ α C : ℝ, 0 < α ∧ α < 3/2 ∧ 0 < C ∧ ∀ j,
      ∀ᶠ i in atTop, Mean.Scaled ν α C (spacing h.pos (j,i)) (amplitude ν S f Q hh h.pos (j,i)) := by
  obtain ⟨α,C,hα,hu,hC,hb⟩ := scaled hν hS hf hw h hh
  refine ⟨α,C,hα,hu,hC,fun j => ?_⟩
  filter_upwards [hb (beat (j+2))] with i hi
  intro x y hxy
  simp only [spacing,tile_scaled,amplitude,scaledUnit,Wall.Read.Word.scale]
  simpa only [mul_comm ((beat (j+2)).val ^ dimension f Q)] using hi x y hxy

theorem mean_reads (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hh : 0 < gain Q)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) (j : ℕ) (q : Fin n → Bool) :
    Mean.Reads atTop (fun _ => ν) (fun i => spacing h.pos (j,i))
      (fun i => amplitude ν S f Q hh h.pos (j,i)) (normalizedKernel Q) (dimension f Q) q := by
  intro z hz
  let s := beat (j+2)
  have hz' : Function.Injective (s.val • z) := (smul_right_injective _ s.property.ne').comp hz
  have hl := reading_limit hν hS hf h (s.val • z) hz' q
  have he : reading (normalizedKernel Q) (dimension f Q) q (s.val • z) =
      reading (normalizedKernel Q) (dimension f Q) q z := by
    unfold reading
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show s.val • z = (fun j => s.val • (1 : Stress.Tensor).mulVec (z j) + 0) by
      funext j; simp,Buffer.cylinder_scale g.conformal k hz s.property]
  rw [he] at hl
  refine hl.congr fun i => ?_
  have ht : tile (reciprocal (u i) (h.pos i)) ∘ (s.val • z) = tile (spacing h.pos (j,i)) ∘ z :=
    funext fun k => (tile_scaled s (reciprocal (u i) (h.pos i)) (z k)).symm
  rw [ht]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [factorAt,Pi.smul_apply,mass_scale _ s.property]
  change (s.val ^ dimension f Q * mass (dimension f Q) (z k)) * _ =
    mass (dimension f Q) (z k) * (s.val ^ dimension f Q * _)
  simp only [Wall.Read.Word.scale]
  ring

end Critical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
