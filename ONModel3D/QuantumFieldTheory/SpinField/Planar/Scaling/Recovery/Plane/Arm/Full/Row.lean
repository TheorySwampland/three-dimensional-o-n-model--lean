module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Weak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Resample
import Mathlib.Tactic.Ring

/-! On one lattice row, an arbitrary bounded diagonal of the finite
samples acts on the vacuum through a weak limit. This limit is the mean
square limit of finite digit readings of the infinite plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Full

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index Patch mesh eventually_mesh)
open Scaling.Equator.Loop.Time.Light.Plane (Whole atom atom_dense atom_limit restrict restrict_bound
  sampleAtom depth depth_spec depth_limit selected selected_subset selected_limit allowance_limit)
open Scaling.Equator.Plane (data sample word measurable_word)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Selection.Network.Eliminate.Origin.Outside (record_integral)
open Hole (Reading)
open NonGaussian (betaChi)
open scoped Topology

variable (ν : ProbabilityMeasure Config) (W : Ultrafilter (ℕ × ℕ)) (i : ℕ)
    (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)

/-- The weak limit in one row of the diagonal applied to the vacuum. -/
def limit : Whole ν := Light.Edge.rowWeak ν W i (Law.seq f hf) ((Light.Plane.vacuum ν).val i)

theorem inner_lattice (b c : Reading) :
    inner ℂ (b.lattice ν) (c.lattice ν) = ((∫ σ, b.value σ * c.value σ ∂ν.toMeasure : ℝ) : ℂ) := by
  change inner ℂ (b.lattice ν).val (c.lattice ν).val = _
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [b.lattice_ae ν, c.lattice_ae ν] with σ hb hc
  rw [hb, hc, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]

private theorem inner_wave (b : Reading) (p : Index) :
    inner ℂ (b.waveVector p) (Law.row f p (Light.Wave.state.val p)) =
      ((∑ w : Law.Words p, Law.mass p w * (b.wave p w * f p w) : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Law.row_apply, Reading.waveVector, Hole.Project.read_apply, RCLike.inner_apply,
    Complex.conj_ofReal]
  change (f p w : ℂ) * (Real.sqrt (Law.mass p w) : ℂ) *
    ((b.wave p w * Real.sqrt (Law.mass p w) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  calc
    _ = (Real.sqrt (Law.mass p w) * Real.sqrt (Law.mass p w)) * (b.wave p w * f p w) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (weight_nonneg _ _)]

variable {ν} (hν : IsFreeBoundaryState betaChi ν) {W}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

include hW in
theorem along {E : Type*} {F : Index → E} {l : Filter E}
    (h : Tendsto F (mesh (pure i)) l) : Tendsto (fun q => F (i, q)) W l := by
  intro s hs
  have h' : ∀ᶠ p in mesh (pure i), F p ∈ s := h hs
  exact hW (eventually_curry_iff.mpr (eventually_pure.mp (eventually_mesh.mp h')))

include hν hW in
private theorem restrict_reading (b : Reading) :
    Tendsto (fun q => ‖restrict ν (i, q) (b.lattice ν) - b.waveVector (i, q)‖) W (𝓝 0) := by
  have hlim : Tendsto (fun p : Index => ∑ x : UniqueCFT.Entropy.Pattern b.s, |b.f x| *
      ‖restrict ν p (atom ν x) - sampleAtom p x‖) (mesh (pure i)) (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun x (_ : x ∈ Finset.univ) =>
      (atom_limit hν (pure i) (x : UniqueCFT.Entropy.Pattern b.s)).const_mul |b.f x|
    simpa only [mul_zero, Finset.sum_const_zero] using h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (along i hW hlim)
  rw [Reading.lattice, map_sum, Reading.waveVector_eq, ← Finset.sum_sub_distrib]
  simp only [map_smul, ← smul_sub]
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs])

include hν hW in
private theorem restrict_vacuum :
    Tendsto (fun q => ‖restrict ν (i, q) ((Light.Plane.vacuum ν).val i) - Light.Wave.state.val (i, q)‖) W (𝓝 0) := by
  let x : UniqueCFT.Entropy.Pattern (∅ : Finset Scaling.Equator.Plane.Bit) := fun _ => false
  have hx : (Light.Plane.vacuum ν).val i = atom ν x := Subtype.ext (Light.Plane.atom_empty ν x).symm
  refine (along i hW (atom_limit hν (pure i) x)).congr fun q => ?_
  rw [hx, Light.Plane.sampleAtom_empty]

private theorem pairing_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : E →L[ℂ] E) (hD : ‖D‖ ≤ 1) (b s x y : E) (hb : ‖b‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖inner ℂ b (D s) - inner ℂ x (D y)‖ ≤ ‖x - b‖ + ‖y - s‖ := by
  have hD' (v : E) : ‖D v‖ ≤ ‖v‖ :=
    (D.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hD)
  have he : inner ℂ b (D s) - inner ℂ x (D y) =
      -(inner ℂ (x - b) (D y)) - inner ℂ b (D (y - s)) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((hD' y).trans hy))
  · exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hb).trans (hD' _))

include hν hW in
/-- The row limit is tested on digit readings by the finite sample sums. -/
theorem pair (b : Reading) :
    Tendsto (fun q : ℕ × ℕ => let p : Index := (i, q)
      ((∑ w : Law.Words p, Law.mass p w * (b.wave p w * f p w) : ℝ) : ℂ)) W
      (𝓝 (inner ℂ (b.lattice ν) (limit ν W i f hf))) := by
  have h := Light.Edge.rowWeak_inner ν W i (Law.seq f hf) (b.lattice ν) ((Light.Plane.vacuum ν).val i)
  have hz := (restrict_reading i hν hW b).add (restrict_vacuum i hν hW)
  rw [add_zero] at hz
  have hd : Tendsto (fun q : ℕ × ℕ => inner ℂ (b.waveVector (i, q))
      (Law.row f (i, q) (Light.Wave.state.val (i, q))) - inner ℂ (restrict ν (i, q) (b.lattice ν))
        (Law.row f (i, q) (restrict ν (i, q) ((Light.Plane.vacuum ν).val i)))) W (𝓝 0) := by
    refine squeeze_zero_norm (fun q => pairing_error _ (Law.norm_row f hf (i, q)) _ _ _ _ ?_ ?_) hz
    · exact Hole.Project.norm_read_le_one _ _ (b.abs_wave_le_one (i, q))
    · exact ((restrict ν (i, q)).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (restrict_bound ν (i, q))).trans
          (UniqueCFT.Entropy.Planar.norm_vacuum _ _).le)
  have he := hd.add h
  rw [zero_add] at he
  refine he.congr fun q => ?_
  dsimp only
  rw [← inner_wave f b (i, q)]
  exact sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Full
end
