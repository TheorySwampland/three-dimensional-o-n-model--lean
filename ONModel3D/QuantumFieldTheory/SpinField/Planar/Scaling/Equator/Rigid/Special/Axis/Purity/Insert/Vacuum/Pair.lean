module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The row norm of a table on the vacuum converges to its reflected
magnetic pairing. One tracking assignment reads both copies since they lie
strictly on opposite sides of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap.Traction (mirror)
open Planar.Stress (position)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Matrix
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t)

/-- The translated table at the height of the insertion. -/
def placed (a : ℝ) (Z : Table) := Table.place (a • QFTInfra.CFT.axis 0) Z

/-- The squared reflection norm predicted by the magnetic law. -/
def pairing (Q : FieldLaw 2) (a : ℝ) (Z : Table) : ℝ :=
  Table.value (normalizedKernel Q) (reflected (placed a Z) * placed a Z)

variable {Z : Table} {a ρ : ℝ}

theorem future (hZ : Z ∈ Clean (ball 0 ρ)) (ha : ρ < a) :
    placed a Z ∈ Clean {x | 0 < x 0} := by
  refine clean_mono ?_ (clean_place (a • QFTInfra.CFT.axis 0) hZ)
  rintro _ ⟨x,hx,rfl⟩
  have h : |x 0| < ρ := (norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx)
  simp only [Set.mem_ofPred_eq,Pi.add_apply,Pi.smul_apply,QFTInfra.CFT.axis,
    Pi.single_eq_same,smul_eq_mul,mul_one]
  linarith only [(abs_lt.mp h).1,ha]

private theorem both (hZ : Z ∈ Clean {x | 0 < x 0}) {π : ℕ → Location → Site}
    (hp : g.Follows π) :
    Tendsto (fun i => ∫ σ, Insert.flip (g.read π Z i) σ * g.read π Z i σ ∂ν.toMeasure)
      atTop (𝓝 (Table.value (normalizedKernel g.Q) (reflected Z * Z))) := by
  let χ (i : ℕ) (x : Location) := axisReflection 0 0 (π i (mirror *ᵥ x))
  have hχ : g.Follows χ := by
    intro x _
    have hc : Continuous (mirror.mulVec : Location → Location) :=
      Matrix.mulVecLin mirror |>.continuous_of_finiteDimensional
    have h := (hc.tendsto _).comp (hp (mirror *ᵥ x) (Set.mem_univ _))
    rw [mirror_twice] at h
    refine h.congr fun i => ?_
    funext j
    change (mirror *ᵥ position (g.a i) (π i (mirror *ᵥ x))) j = _
    rw [mirror,Matrix.mulVec_diagonal]
    fin_cases j <;> simp [position,χ,axisReflection,mirror]
  have hi : Function.Injective mirror.mulVec :=
    (show Function.Involutive mirror.mulVec from mirror_twice).injective
  have hz : reflected Z ∈ Clean {x | x 0 < 0} := by
    refine clean_mono ?_ (clean_push (fun _ => 1) hi.injOn hZ)
    rintro _ ⟨x,hx,rfl⟩
    simpa [mirror,Matrix.mulVec_diagonal] using hx
  have hs : Disjoint {x : Location | x 0 < 0} {x | 0 < x 0} :=
    Set.disjoint_left.mpr fun x hn hp => lt_asymm (show x 0 < 0 from hn) hp
  obtain ⟨ϖ,hϖ,h₁,h₂⟩ := g.combine hχ hp hz hZ hs
  have hprod := clean_mul hz hZ hs
  have hU : reflected Z * Z ∈ Clean Set.univ := clean_mono (Set.subset_univ _) hprod
  refine (sample_limit hν g.raw g.probe g.vanishing g.limit hU hϖ).congr fun i => ?_
  have he : χ i ∘ mirror.mulVec = axisReflection 0 0 ∘ π i :=
    funext fun x => congrArg (axisReflection 0 0 ∘ π i) (mirror_twice x)
  have hread : g.read ϖ (reflected Z) i = Insert.flip (g.read π Z i) := by
    rw [h₁,Grid.read,reflected,sample_push,he]
    rfl
  change (∫ σ, g.read ϖ (reflected Z * Z) i σ ∂ν.toMeasure) = _
  have hmul : g.read ϖ (reflected Z * Z) i = g.read ϖ (reflected Z) i * g.read ϖ Z i :=
    sample_mul _ _
  rw [hmul,hread,h₂]
  rfl

local notation "Ω" => UniqueCFT.Entropy.Planar.vacuum Planar.Recovery.Plane.face ν.toMeasure

theorem row_limit (hZ : Z ∈ Clean (ball 0 ρ)) (hρ : 0 < ρ) (ha : 16*ρ < a) :
    Tendsto (fun i => ‖g.row g.cell Z a a i Ω‖^2) U (𝓝 (pairing g.Q a Z)) := by
  let v := a • (QFTInfra.CFT.axis 0 : Location)
  let d (i : ℕ) := lift (2*count t a i)
  have ha' : 0 < a := by linarith only [hρ,ha]
  have h := both g (future hZ (by linarith only [hρ,ha] : ρ < a))
    (g.follows_displaced g.follows_cell (g.track_time ha'.le))
  refine (h.mono_left g.large).congr' ?_
  filter_upwards [g.inside g.follows_cell hρ.le hZ,wall_below g.tends hρ.le ha] with i hi hw
  have he : g.read (Grid.displaced g.cell v d) (placed a Z) i =
      above (g.read g.cell Z i) (2*count t a i) := g.displaced_read _ _ _ _ _
  dsimp only [Grid.row]
  rw [he,square hν _ hi (by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
