module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Monic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A product of magnetic marks is the same joint measurement as a
monomial of the physical grid, with the exact unit conversion once
per magnetic coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Axis.Purity.Insert (Grid)
open Selection.Network.Mobius.Table (monic sample)
open Selection.Observation.Estimate.Single (spin)
open Equator.Quiet.Profile (amp amp_pos)
open Critical.Interaction (Scales)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t) {m : ℕ}
    {X : ℕ → Observable} {sites : ℕ → Point 2 → Site} {Δ : ℝ}

theorem grid_monomial (sites : ℕ → Point 2 → Site) (k : Fin m → Fin 2) (y : Config 2 m)
    (i : ℕ) (σ : SpinConfiguration 2) :
    g.read sites (monic k y) i σ = calibration g i ^ m *
      ∏ j, magnetic ν (t i) (k j) (QFTInfra.LatticeMaximalCorrelation.translate (sites i (y j)) σ) := by
  have he : calibration g i ^ m = ∏ _ : Fin m, calibration g i := by simp
  rw [he, ← Finset.prod_mul_distrib, Grid.read, sample, monic, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hp := amp_pos ν (t i)
  simp only [MvPolynomial.eval_X, magnetic, Pi.smul_apply, smul_eq_mul, spin,
    QFTInfra.LatticeMaximalCorrelation.translate, add_zero, calibration]
  field_simp

theorem measured_word (sites : ℕ → Point 2 → Site) (k : Fin m → Fin 2) (y : Config 2 m)
    (i : ℕ) (v : Site) (X : ℕ → Observable) :
    Gap.pairing ν (X i * g.read sites (monic k y) i) (shift v (X i)) =
      calibration g i ^ m * product ν (slots ν t X (symbols k)) i (marked v (sites i ∘ y)) := by
  rw [Gap.pairing, product, Transfer.productWord, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by funext z; simp [QFTInfra.LatticeMaximalCorrelation.translate]
  simp only [Pi.mul_apply, grid_monomial, Fin.prod_univ_succ, slots, slot, symbols, marked,
    Fin.cons_zero, Fin.cons_succ, Function.comp_apply, he]
  change X i σ * _ * X i (QFTInfra.LatticeMaximalCorrelation.translate v σ) = _
  ring

theorem Table.monomial (A : Table u ν t X) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hs : Scales g.Q Δ) (hsites : g.Follows sites) {x : Point 2} {v : ℕ → Site}
    (hx : Tendsto (fun i => Stress.position (g.a i) (v i)) u (𝓝 x))
    (k : Fin m → Fin 2) {y : Config 2 m} (hy : Function.Injective (marked x y)) :
    Tendsto (fun i => Gap.pairing ν (X i * g.read sites (monic k y) i) (shift (v i) (X i))) u
      (𝓝 (A.H _ (symbols k) (marked x y))) := by
  have hc := ((calibration_limit g hP hs).mono_left g.large).pow m
  have hl := (A.read (symbols k)).moving hy (grid_limit g hx hsites y)
  have h := hc.mul hl
  rw [one_pow, one_mul] at h
  exact h.congr fun i => (measured_word g sites k y i (v i) X).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
