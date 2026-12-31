module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Polynomial

/-! The empty word reads the constant one at every radius. The scaling
action preserves the pairing of the empty word with each exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond (State Observable)
open Bond.Single (vector)
open Bond.Single.Barrier.Compact (from_strong)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Equator.Rigid.Special (primaryLaws)
open Stress.Shear.Net.Window (Atom radial placed reflected empty_radial)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {p : Ultrafilter ℕ} {t : Spacing} {Δ : ℝ}

private theorem empty_observation (ν : State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (t : Spacing) {n : ℕ} (hn : 0 < n) :
    Read.observation ν hS f Q Δ t Read.empty hn = 1 := by
  apply ContinuousMap.ext
  intro σ
  let a := reciprocal n hn
  let ω := (probeUnit ν S f a).val • S a σ
  let R := Read.specimen Q Δ t Read.empty
  exact Fintype.prod_empty (fun i : Fin 0 => Read.gain Q *
    ω (componentTest (N := 2) (R.color i) (R.test i)))

private theorem empty_reflected (hm : Collision.HasProducts (normalizedLaw Q)) (Δ : ℝ) :
    reflected hm Δ 0 quarter Read.empty = placed hm Δ 0 quarter Read.empty := by
  have he : Read.empty.val.invert Δ = Read.empty.val := by
    change Stress.Multiple.Expansion.Window.Block.mk 0 Fin.elim0 _ =
      Stress.Multiple.Expansion.Window.Block.mk 0 Fin.elim0 _
    exact congrArg (Stress.Multiple.Expansion.Window.Block.mk 0 Fin.elim0)
      (Subsingleton.elim _ _)
  rw [reflected,placed,he]

theorem vacuum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q (dimension f Q)) :
    Observed ν hS f Q (dimension f Q) h.pos p t (fun _ => 1)
      (Dose.Neutral.Dipole.vacuum (normalizedKernel Q) (dimension f Q)) := by
  intro w
  have sys := Equator.Rigid.Special.Radial.primary_system hν hS hf hQ
  have hm := sys.regular.products
  have hs (a : Atom) := from_strong hk (Read.polynomial hν hS hf h sc hm t a)
  have ht := (hs Read.empty).inner h.limit.1 hk (hs (Read.atom w))
  have he : radial (normalizedKernel Q) (dimension f Q) Read.empty.val =
      Dose.Neutral.Dipole.vacuum (normalizedKernel Q) (dimension f Q) :=
    empty_radial sys.geometry.conformal
  rw [LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,empty_reflected,
    ← Stress.Shear.Net.Window.cross hm sys.moments sys.normalized sys.geometry.conformal,he] at ht
  refine ht.congr fun i => ?_
  rw [empty_observation,real_inner_comm,vector,vector,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic
end
