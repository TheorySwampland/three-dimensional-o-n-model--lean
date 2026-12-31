module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Window.Place
public import ONModel3D.StatisticalMechanics.BondTransform
import Mathlib.Tactic

/-! An extra one-site test on a block changes each local Gibbs identity
by an amount bounded independently of the block and its location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open Filter MeasureTheory PhaseDiagram Stiffness.Window
open Typical (cube cube_card)
open scoped Topology

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
  {β h t : ℝ} {Λ S : Finset Site} {n : ℕ}

def source (F : C(Spin N, ℝ)) (B : Finset T) (t : ℝ) : C(PeriodicConfig N T, ℝ) :=
  ⟨fun η => t * ∑ i ∈ B, F (η i), continuous_const.mul
    (continuous_finsetSum _ fun i _ => F.continuous.comp (continuous_apply i))⟩

def energy (F : C(Spin N, ℝ)) (B : Finset T) (h t : ℝ) : C(PeriodicConfig N T, ℝ) :=
  source (spinCoordinate N 0) Finset.univ h + source F B t

omit [Fintype T] in
private theorem exterior (p : Site →+ T) (F : C(Spin N, ℝ)) (B : Finset T)
    (ht : 0 ≤ t) (x : T) (Λ : Finset Site) :
    ∃ O : PeriodicConfig N T → ℝ, Continuous O ∧ DependsOn O (p '' (Λ : Set Site))ᶜ ∧
      ∀ η, |shiftLoad (-x) (source F B t) η - O η| ≤ t * (Λ.card * ‖F‖) := by
  let z : ↥(FixedCenter.Large.Angle.cube 1) :=
    ⟨0, Typical.mem_cube.mpr (fun _ => by simp)⟩
  let Y : Unit → C(↥(FixedCenter.Large.Angle.cube 1) → Spin N, ℝ) :=
    fun _ => ⟨fun ω => F (ω z), F.continuous.comp (continuous_apply z)⟩
  have hb (θ : Unit) (ω) : |Y θ ω| ≤ ‖F‖ := F.norm_coe_le_norm _
  have he : source F B t = load Y p B (fun _ => ()) t := by
    ext η
    simp only [source, load, ContinuousMap.coe_mk, Y, Function.comp_apply,
      FixedCenter.Large.Angle.chart, z, map_zero, add_zero]
  rw [he]
  simpa only [one_pow, one_mul] using
    exists_exterior_load (p := p) hb ht B (fun _ => ()) x Λ

theorem defect_shift (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (G : C(Pattern N S, ℝ)) (F : C(Spin N, ℝ)) (B : Finset T)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (x : T) :
    |∫ η, defect β Λ G (extendPeriod p (torusShift x η))
      ∂(loadLaw β p (energy F B h t)).toMeasure| ≤
        2 * ‖observe G‖ * (Real.exp (h * (Λ.card * ‖spinCoordinate N 0‖) + t * (Λ.card * ‖F‖)) - 1) := by
  obtain ⟨U,hU,h₁,h₂⟩ := exterior p (spinCoordinate N 0) Finset.univ hh x Λ
  obtain ⟨V,hV,h₃,h₄⟩ := exterior p F B ht x Λ
  rw [integral_loadLaw_shift β p _ x (F := fun η => defect β Λ G (extendPeriod p η))
    ((defect β Λ G).continuous.comp (continuous_extendPeriod N p))]
  refine abs_integral_defect_le hp G _ (O := fun σ => U σ + V σ) (hU.add hV)
    (fun σ τ he => congrArg₂ (· + ·) (h₁ he) (h₃ he)) (fun η => ?_)
  change |shiftLoad (-x) (source (spinCoordinate N 0) Finset.univ h) η + shiftLoad (-x) (source F B t) η -
    (U η + V η)| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h₂ η) (h₄ η))

theorem defect_cube (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (G : C(Pattern N S, ℝ)) (F : C(Spin N, ℝ)) (B : Finset T)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hn : 1 ≤ n) :
    |∫ σ, defect β Λ G σ
      ∂(cubeLaw hn (periodLaw p (loadLaw β p (energy F B h t)))).toMeasure| ≤
        2 * ‖observe G‖ * (Real.exp (h * (Λ.card * ‖spinCoordinate N 0‖) + t * (Λ.card * ‖F‖)) - 1) := by
  have hn' : 0 < (n:ℝ)^3 := by positivity
  rw [integral_cubeLaw _ _ (defect β Λ G).continuous, abs_div, abs_of_pos hn',
    div_le_iff₀ hn', mul_comm _ ((n:ℝ)^3)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Nat.cast_pow, ← cube_card, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_translate _ _ (defect β Λ G).continuous, integral_periodLaw _ _
    (F := fun σ => defect β Λ G (StatisticalMechanics.shift x σ))
    ((defect β Λ G).continuous.comp (continuous_shift _))]
  simp only [shift_extendPeriod]
  exact defect_shift hp G F B hh ht (p x)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
end
