module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Clip.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Clip.Test
import Mathlib.Tactic.Linarith

/-! Both spin components use one free-volume variance estimate at all
sufficiently fine meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Recovery (location)
open scoped BoundedContinuousFunction
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}
    {a ε T : ℝ} {g : SpinTest 2} {n : ℕ}

private theorem signal_second (hν : IsFreeBoundaryState betaChi ν) {D : ℝ} (ha : 0 < a)
    (hn : 0 < n) (hn' : 1 ≤ a * (n:ℝ)) {z : ℝ} (hz : 0 < z)
    (hw : z * unit ν ⌊2*a*(n:ℝ)⌋₊ ≤ D) (g : SpinTest 2) (i : Fin 2) :
    (∫ σ, Signal.field (box ⌊a*(n:ℝ)⌋₊)
      (weightAt g (reciprocal n hn) z i) i σ ^ 2 ∂(freeCube ⌊a*(n:ℝ)⌋₊).toMeasure) ≤
      27 * a^3 * D^2 * (2*a)^3 * (SchwartzMap.seminorm ℝ 0 0 g)^2 := by
  let r := ⌊a*(n:ℝ)⌋₊
  have he := Signal.integral_even_volume_le hν (Critical.Cut.box_subset
    (show r ≤ 4*r by omega)) (weightAt g (reciprocal n hn) z i) i 1
  simp only [Nat.mul_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at he
  refine he.trans (variance_cost hν ha hn hn' hz (apply_nonneg _ _) hw _ (fun x => ?_))
  have hb := (PiLp.norm_apply_le (g (location (reciprocal n hn) x)) i).trans
    (g.norm_le_seminorm ℝ _)
  have hd := mul_nonneg (pow_nonneg (reciprocal n hn).property.le 3) hz.le
  rw [weightAt,abs_mul,abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans hb) hd

theorem bounded_second (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : 0 < a) (hg : ∀ x, a/2 ≤ ‖x‖ → g x = 0) :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      (∫ σ, reading ν S p n hn g σ ^ 2 ∂(freeCube ⌊a*(n:ℝ)⌋₊).toMeasure) ≤ B := by
  obtain ⟨D,hD,hd⟩ := shell_bound hν hS hp (mul_pos two_pos ha)
  let E := 27 * a^3 * D^2 * (2*a)^3 * (SchwartzMap.seminorm ℝ 0 0 g)^2
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨2*E + 2*E + 1,by positivity,?_⟩
  filter_upwards [hd,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/a)]
    with n hn' hn'' hn
  have ha' : 1 ≤ a * (n:ℝ) := (div_le_iff₀' ha).mp hn''
  let z := probeUnit ν S p (reciprocal n hn)
  let W i := Signal.field (box ⌊a*(n:ℝ)⌋₊) (weightAt g (reciprocal n hn) z.val i) i
  have hw (i : Fin 2) : (∫ σ, W i σ ^ 2 ∂(freeCube ⌊a*(n:ℝ)⌋₊).toMeasure) ≤ E :=
    signal_second hν ha hn ha' z.property (hn' hn) g i
  have hc (i : Fin 2) : Continuous (W i) := Signal.continuous_field ..
  let μ := (freeCube ⌊a*(n:ℝ)⌋₊).toMeasure
  have hi (i : Fin 2) : Integrable (fun σ => W i σ ^ 2) μ :=
    ((hc i).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [reading_eq ν hS p hg hn]
  simp only [Fin.sum_univ_two]
  have hu := ((hc 0).add (hc 1)).pow 2
  refine (integral_mono (hu.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hi 0).const_mul (2:ℝ)).add ((hi 1).const_mul (2:ℝ))) (fun σ => ?_)).trans ?_
  · change (W 0 σ + W 1 σ)^2 ≤ (2:ℝ)*W 0 σ ^2 + (2:ℝ)*W 1 σ ^2
    linarith only [sq_nonneg (W 0 σ - W 1 σ)]
  rw [integral_add' ((hi 0).const_mul _) ((hi 1).const_mul _),integral_const_mul,integral_const_mul]
  linarith only [hw 0,hw 1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
end
