module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Component
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import Mathlib.Tactic.Linarith

/-! The first component on the positive time axis determines the
entire separated covariance. Rotation and translation are taken from
reconstruction at the given cluster law, before any scale invariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open FirstZero.Ball (RealWord word_limit)
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

def line (μ : FieldLaw 2) (r : ℝ) := Magnetic.kernel μ 2 ![0, 0] ![axisPoint r, 0]

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
  {x y : Point 2} {r : ℝ}

theorem cluster_orthogonal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {p : RealTest} (hμ : μ ∈ clusterLaws ν S p) : OrthogonalLaw μ := by
  obtain ⟨a, _, hl⟩ := hμ
  exact orthogonal_of_tendsto hl (fun j => orthogonal_law hν hS _ (a j))

theorem components (ho : OrthogonalLaw μ) (i j : Fin 2) (f g : RealTest) :
    RealWord μ ![i, j] ![f, g] =
      if i = j then RealWord μ ![0, 0] ![f, g] else 0 := by
  simp only [RealWord, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    simpa only [Equiv.swap_apply_left] using Collision.permuted_pair ho (Equiv.swap 0 i) 0 0 f g
  rw [ite_eq_right hij]
  exact ConformalFieldTheory.off_component ho hij f g

theorem pair_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    PairLimit μ (fun x y => 2 * Magnetic.kernel μ 2 ![0, 0] ![x, y]) := by
  obtain ⟨_, _, hm, hk, _⟩ := Magnetic.reconstructs hν hS hp hμ
  intro x y hxy f g r hr hf hg
  have hi : Function.Injective (![x, y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  have hb : ∀ n k, IsUnitBumpAt (![f n, g n] k) (![x, y] k) (r n) := by
    intro n k
    fin_cases k
    · exact hf n
    · exact hg n
  simpa only [RealWord, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    pair, windowPair] using! (word_limit hm.1 hk ![0, 0] hi hr hb).const_mul 2

theorem radial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hxy : x ≠ y) :
    Magnetic.kernel μ 2 ![0, 0] ![x, y] = line μ (radius (x - y)) := by
  obtain ⟨M, W, hr, _⟩ := Magnetic.reconstructs hν hS hp hμ
  obtain ⟨Q, hQ, he⟩ := NonGaussian.Harmonic.Magnetic.axis (x - y)
  have hh := FirstZero.Heat.motion ⟨M, W, hr⟩ (pair_limit hν hS hp hμ) hxy hQ
  rw [he, ← radius_eq_length] at hh
  exact mul_left_cancel₀ two_ne_zero hh

theorem pair_line (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (i j : Fin 2) (hxy : x ≠ y) :
    Magnetic.kernel μ 2 ![i, j] ![x, y] = if i = j then line μ (radius (x - y)) else 0 := by
  obtain ⟨_, _, hm, hk, _⟩ := Magnetic.reconstructs hν hS hp hμ
  have hi : Function.Injective (![x, y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  let f := fun n => Rotation.probes (![x, y] : Config 2 2) n
  have ht (i j : Fin 2) := word_limit hm.1 hk ![i, j] hi
    Rotation.radius_tendsto (Rotation.probes_bump ![x, y])
  have he (n : ℕ) : RealWord μ ![i, j] (f n) =
      if i = j then RealWord μ ![0, 0] (f n) else 0 := by
    have ha : f n = ![f n 0, f n 1] := by funext k; fin_cases k <;> rfl
    rw [ha]
    exact components (cluster_orthogonal hν hS hμ) i j _ _
  rw [← radial hν hS hp hμ hxy]
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    exact tendsto_nhds_unique_of_eventuallyEq (ht i j) (ht 0 0)
      (Eventually.of_forall fun n => (he n).trans (ite_eq_left hij))
  · rw [ite_eq_right hij]
    exact tendsto_nhds_unique_of_eventuallyEq (ht i j) tendsto_const_nhds
      (Eventually.of_forall fun n => (he n).trans (ite_eq_right hij))

theorem line_timeAct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (s : ℝ) (hr : 0 < r) :
    line μ (Real.exp s * r) = Orbit.gain p (Selection.Speed.spacing s) μ ^ 2 *
      line (Orbit.timeAct p s μ) r := by
  let X := (![axisPoint (Real.exp s * r), 0] : Config 2 2)
  have hi : Function.Injective X :=
    Matrix.injective_pair_iff_ne.mpr (axis_ne (mul_pos (Real.exp_pos s) hr))
  have he : (fun i => (Selection.Speed.spacing s).val • X i) = ![axisPoint r, 0] := by
    funext i
    fin_cases i
    · funext j
      by_cases hj : j = 0
      · simp [X, Selection.Speed.spacing, axisPoint, hj, Real.exp_neg]
      · simp [X, axisPoint, hj]
    · simp [X]
  have hh := Magnetic.kernel_act hν hS hp hμ (Selection.Speed.spacing s) ![0, 0] hi
  rw [he] at hh
  exact hh

theorem continuous_line (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) : ContinuousOn (line μ) (Set.Ioi 0) := by
  have haxis : Continuous axisPoint := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0 <;> simp [axisPoint, hi, continuous_id', continuous_const]
  have hf : Continuous (fun t => (![axisPoint t, 0] : Config 2 2)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact haxis
    · exact continuous_const
  obtain ⟨_, _, _, hk, _⟩ := Magnetic.reconstructs hν hS hp hμ
  exact (hk 2 ![0, 0]).1.continuousOn.comp hf.continuousOn fun _ ht =>
    Matrix.injective_pair_iff_ne.mpr (axis_ne ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
