module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Action
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Definition

/-! The scaled, reflected word factors as a literal product of lattice
readings. This identity precedes all limiting operations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Planar.Stress Planar.Stress.Geometry
open Multiple.Expansion.Window
open Uniqueness.Rank.Radial.Wall
open Planar.Recovery.Layer.Match.Sphere (Row unit rev)
open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {z : Point 2} {t : Spacing} {r : ℝ}

def joint (Δ : ℝ) (ht : 4 ≤ t.val) (w : Word) (hz : radius z = 1/2)
    (hr : r < 1/16) (b : Kelvin.Bump z r) : Word :=
  smear w.l (narrow_valid Δ ht w) (narrow_small Δ ht w) hz hr b

private theorem remote (Q : FieldLaw 2) (Δ : ℝ) (t : Spacing) (w : Word) :
    Dual.remote Δ (Read.block Q (w.block.place Δ (Bond.Single.reciprocalScale t) 0)) =
      Read.specimen Q Δ t (Read.atom w) := by
  let a := Read.atom w
  let s := Bond.Single.reciprocalScale t
  change (((Read.block Q a.val).shrink Δ s).invert Δ).shrink Δ quarter = _
  have he : width quarter (rev s) = width t quarter := by
    apply Subtype.ext
    change quarter.val * (t.val⁻¹)⁻¹ = t.val * quarter.val
    rw [inv_inv,mul_comm]
  rw [Row.shrink_invert (Read.block_inside Q a).good,Row.shrink_shrink,he,
    Read.specimen,Dual.remote,Row.shrink_shrink]

private theorem factor (Q : FieldLaw 2) (Δ : ℝ) (ht : 4 ≤ t.val) (w : Word)
    (hz : radius z = 1/2) (hr : r < 1/16) (b : Kelvin.Bump z r) (ω : Field 2) :
    (Read.specimen Q Δ unit (Read.atom (joint Δ ht w hz hr b))).apply ω =
    (Read.specimen Q Δ unit (Kelvin.atom b hz hr)).apply ω *
      (Read.specimen Q Δ t (Read.atom w)).apply ω := by
  rw [← remote Q Δ t w,Read.specimen,Row.shrink_unit,Read.specimen,Row.shrink_unit]
  let F := fun (i : Fin 2) (f : RealTest) =>
    Read.gain Q * ω (componentTest i (placeTest Δ quarter 0 (kelvin Δ f)))
  change (∏ i : Fin (w.n+1), F ((Fin.cons 0 w.l : Fin (w.n+1) → Fin 2) i)
    ((Fin.cons b.g (narrow Δ t w) : Fin (w.n+1) → RealTest) i)) =
    (∏ _ : Fin 1, F 0 b.g) * (∏ i, F (w.l i) (narrow Δ t w i))
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.prod_univ_one]

theorem observation_product (ν : Bond.State) {S : LatticeFamily} (hS : IsRawField S)
    (f : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (ht : 4 ≤ t.val) (w : Word)
    (hz : radius z = 1/2) (hr : r < 1/16) (b : Kelvin.Bump z r)
    {n : ℕ} (hn : 0 < n) :
    Read.observation ν hS f Q Δ unit (Read.atom (joint Δ ht w hz hr b)) hn =
    Read.observation ν hS f Q Δ unit (Kelvin.atom b hz hr) hn *
      Read.observation ν hS f Q Δ t (Read.atom w) hn := by
  ext σ
  exact factor Q Δ ht w hz hr b
    ((probeUnit ν S f (reciprocal n hn)).val • S (reciprocal n hn) σ)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
