module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row

/-! A diagonal applied to one thermal vacuum has a weak limit on
that row. Test it on finite digit tables using the restriction
maps matched to the same temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open UniqueCFT.Entropy
open Equator.Loop.Time
open Light (Index Patch mesh)
open Equator.Plane (data word)
open Planar.Recovery.Plane.Hole (Reading)


open Light.Plane (atom)
open Margin (waveVector waveVector_eq)
open Planar.Recovery.Plane.Arm.Full (along pairing_error)

variable (β : ℕ → Band) (W : Ultrafilter (ℕ × ℕ)) (i : ℕ)
    (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)

local notation "ν" => XY.freeState (β i)

def limit : Whole (β i) := Edge.rowWeak (β i) W i (Law.seq f hf) (unitVector (β i))

private theorem inner_wave (b : Reading) (p : Index) :
    inner ℂ (waveVector (β p.1) b p) (Law.row f p ((state β).val p)) =
      ((∑ w : Law.Words p, Law.mass β p w * (b.wave p w * f p w) : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Law.row_apply, waveVector, Recovery.Plane.Hole.Project.read_apply, RCLike.inner_apply,
    Complex.conj_ofReal]
  change (f p w : ℂ) * (Real.sqrt (Law.mass β p w) : ℂ) *
    ((b.wave p w * Real.sqrt (Law.mass β p w) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  calc
    _ = (Real.sqrt (Law.mass β p w) * Real.sqrt (Law.mass β p w)) * (b.wave p w * f p w) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (weight_nonneg _ _)]

variable {W} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

include hW in
private theorem restrict_reading (b : Reading) :
    Tendsto (fun q => ‖restrict (β i) (i, q) (b.lattice ν) - waveVector (β i) b (i, q)‖) W (𝓝 0) := by
  have hlim : Tendsto (fun p : Index => ∑ x : UniqueCFT.Entropy.Pattern b.s, |b.f x| *
      ‖restrict (β i) p (atom ν x) - sampleAtom (β i) p x‖) (mesh (pure i)) (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun x (_ : x ∈ Finset.univ) =>
      (atom_limit (β i) (pure i) (x : UniqueCFT.Entropy.Pattern b.s)).const_mul |b.f x|
    simpa only [mul_zero, Finset.sum_const_zero] using h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (along i hW hlim)
  rw [Reading.lattice, map_sum, waveVector_eq, ← Finset.sum_sub_distrib]
  simp only [map_smul, ← smul_sub]
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs])

include hW in
private theorem restrict_vacuum :
    Tendsto (fun q => ‖restrict (β i) (i, q) (unitVector (β i)) - (state β).val (i, q)‖) W (𝓝 0) := by
  let x : UniqueCFT.Entropy.Pattern (∅ : Finset Scaling.Equator.Plane.Bit) := fun _ => false
  have hx : unitVector (β i) = atom ν x := Subtype.ext (Light.Plane.atom_empty ν x).symm
  refine (along i hW (atom_limit (β i) (pure i) x)).congr fun q => ?_
  rw [hx, sampleAtom_empty]
  rfl

include hW in
/-- The row limit is tested on digit readings by the finite sample sums. -/
theorem pair (b : Reading) :
    Tendsto (fun q : ℕ × ℕ => let p : Index := (i, q)
      ((∑ w : Law.Words p, Law.mass β p w * (b.wave p w * f p w) : ℝ) : ℂ)) W
      (𝓝 (inner ℂ (b.lattice ν) (limit β W i f hf))) := by
  have h := Edge.rowWeak_inner (β i) W i (Law.seq f hf) (b.lattice ν) (unitVector (β i))
  have hz := (restrict_reading β i hW b).add (restrict_vacuum β i hW)
  rw [add_zero] at hz
  have hd : Tendsto (fun q : ℕ × ℕ => inner ℂ (waveVector (β i) b (i, q))
      (Law.row f (i, q) ((state β).val (i, q))) - inner ℂ (restrict (β i) (i, q) (b.lattice ν))
        (Law.row f (i, q) (restrict (β i) (i, q) (unitVector (β i))))) W (𝓝 0) := by
    refine squeeze_zero_norm (fun q => pairing_error _ (Law.norm_row f hf (i, q)) _ _ _ _ ?_ ?_) hz
    · exact Recovery.Plane.Hole.Project.norm_read_le_one _ _ (b.abs_wave_le_one (i, q))
    · exact ((restrict (β i) (i, q)).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (restrict_bound (β i) (i, q))).trans
          (UniqueCFT.Entropy.Planar.norm_vacuum _ _).le)
  have he := hd.add h
  rw [zero_add] at he
  refine he.congr fun q => ?_
  dsimp only
  rw [← inner_wave β f b (i, q)]
  exact sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full
end
