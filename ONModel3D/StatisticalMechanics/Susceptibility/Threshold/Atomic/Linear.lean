module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! Linear combinations of observations on the same mesh use the same
exterior test. This test only reads spins outside the full open ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open Bond (State Observable width ball)
open Uniqueness.Rank.Radial.Wall
open Stress.Shear.Net.Window (Atom)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {X Y : ℕ → Observable} {p : Ultrafilter ℕ} {t : Spacing}
    {hu : ∀ i, 0 < u i} {hS : IsRawField S} {Δ : ℝ} {x y : Read.space Q Δ}

theorem Observed.sub (hx : Observed ν hS f Q Δ hu p t X x)
    (hy : Observed ν hS f Q Δ hu p t Y y) :
    Observed ν hS f Q Δ hu p t (fun i => X i - Y i) (x-y) := by
  intro w
  dsimp only
  rw [inner_sub_left]
  refine ((hx w).sub (hy w)).congr fun i => ?_
  let Z := Read.observation ν hS f Q Δ t (Read.atom w) (hu i)
  have hi (V : Observable) : Integrable (fun σ => V σ * Z σ) ν.toMeasure :=
    (V.continuous.mul Z.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [ContinuousMap.sub_apply,sub_mul]
  rw [integral_sub (hi (X i)) (hi (Y i))]

theorem Observed.smul (hx : Observed ν hS f Q Δ hu p t X x) (c : ℝ) :
    Observed ν hS f Q Δ hu p t (fun i => c • X i) (c • x) := by
  intro w
  dsimp only
  rw [real_inner_smul_left]
  refine ((hx w).const_mul c).congr fun i => ?_
  simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem observation_exterior (ν : State) (hS : IsRawField S)
    (f : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (t : Spacing) (a : Atom)
    {n : ℕ} (hn : 0 < n) :
    DependsOn (Read.observation ν hS f Q Δ t a hn) (ball (width t.val n) : Set Site)ᶜ := by
  let b := reciprocal n hn
  let R := Read.specimen Q Δ t a
  intro σ τ he
  refine congrArg R.rule (funext fun i => ?_)
  let g := componentTest (N := 2) (R.color i) (R.test i)
  have hs := ((lattice_scaled hS (probeUnit ν S f)) b).2
  refine ((hs σ g).congr_fun ?_).unique (hs τ g)
  intro x
  by_cases hx : x ∈ ball (width t.val n)
  · have hh : radius (fun j => b.val * (x j:ℝ)) ≤ t.val/4 := by
      unfold b
      rw [Bond.radius_sample,div_le_iff₀ (Nat.cast_pos.mpr hn)]
      exact (Bond.mem_ball.mp hx).le.trans_eq (by unfold width; ring)
    have hg : g (fun j => b.val * (x j:ℝ)) = 0 := by
      by_contra hg'
      exact hh.not_gt ((Read.specimen_support Q Δ t a).2 i
        (Stress.Geometry.Probe.component_support _ _ (subset_tsupport _ hg')))
    rw [hg,inner_zero_left,inner_zero_left]
  rw [he x hx]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic
end
