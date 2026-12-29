module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Schwarz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Gate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Square
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Positivity

/-! The cut region can vary with the volume. Test the response against
its own mean and bound the absolute first moment uniformly before
passing to the exterior volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace
open Stress.Geometry
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr)
open Uniqueness.Rank.Radial Angular
open Angular.Lattice (Probe Angle mean scalar gap)
open Angular.Response (domain cost major)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Replica.Matching (charge)

variable {n : ℕ} {D : Set (Point 2)} {α C B Δ : ℝ} {a b : Spacing} {ν π : Bond.State}
    {ξ : Probe}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Angular.Response (observable cost_nonneg)
open Schwarz (photo)
open Removal (covered region)
variable {J : ℝ}

theorem first (hD : IsCompact D) {q : Fin n → Bool} (hA : MemLp (ξ.mode q) 2 (domain D n))
    (E : Angle →L[ℝ] ℝ) (hJ : 0 ≤ J)
    (hm : MemLp (mixed π ξ q) 2 ((domain D n).prod (domain D n)))
    (hh : cost ((domain D n).prod (domain D n)) (mixed π ξ q) ≤ J^2) :
    (∫ σ, |observable (photo E (ξ.mode q) (domain D n)) σ| ∂π.toMeasure) ≤
      Real.sqrt (cost (domain D n) (fun z => E (ξ.mode q z)) * J) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let Z := photo E (ξ.mode q) (domain D n)
  let f z := E (ξ.mode q z)
  let P := (domain D n).prod (domain D n)
  have hf : MemLp f 2 (domain D n) := E.comp_memLp' hA
  let F := fun z : Config 2 n × Config 2 n => f z.1 * f z.2
  let H := fun z : Config 2 n × Config 2 n => mean π (ξ.mode q z.1 * ξ.mode q z.2)
  have hi : Integrable (fun z => (F z)^2) P := by
    simpa only [F,mul_pow] using hf.integrable_sq.mul_prod hf.integrable_sq
  have hk : Integrable (fun z => (H z)^2) P := by
    simpa only [mixed,sq_abs,H] using hm.integrable_sq
  have he : cost P F = cost (domain D n) f ^ 2 := by
    simp only [cost,F,mul_pow,P]
    rw [integral_prod_mul (fun z => f z ^ 2) (fun z => f z ^ 2),sq]
  have hh' : cost P H ≤ J^2 := by simpa only [mixed,cost,sq_abs,H,P] using hh
  have hp : (∫ σ, |observable Z σ| ∂π.toMeasure)^2 ≤ mean π (Z*Z) := by
    have hb := Stress.Fixed.Construction.integral_abs_sq_le π (observable Z).continuous
    simpa only [sq] using! hb
  refine Real.le_sqrt_of_sq_le (hp.trans ?_)
  rw [show mean π (Z*Z) = ∫ z, F z * H z ∂P from Schwarz.second E hA π]
  refine (le_abs_self _).trans ((OrderedPhase.Wick.abs_integral_mul_le_sqrt hi hk).trans ?_)
  change Real.sqrt (cost P F) * Real.sqrt (cost P H) ≤ cost (domain D n) f * J
  rw [he,Real.sqrt_sq (cost_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hJ,hh'⟩) (cost_nonneg ..)

variable {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
    {Y : ℕ → Length.Band} {s t : ℕ → Spacing} {p M U A : ℝ} {N : ℕ} {X : ℕ → Probe}

theorem price (ha : Aligned L Y s u) (ht : Expansion.Trial L G H r u w Δ p C M U N)
    (hC : 0 < C) (j : ℕ) (hD : IsCompact D) (hl : 0 < α) (hu : α < 3/2)
    (hb : ∀ᶠ i in atTop, Bound (L i).state D α A B (t i) (X i))
    (hs : ∀ᶠ i in atTop, ∀ᶠ k in atTop, ∀ x ∈ D, (X i).site x ∈ covered s j i k)
    (q : Fin n → Bool) :
    ∃ R : ℝ, ∀ᶠ i in atTop,
      let f z := pairer (L i).state (source L G H r w i) ((X i).mode q z)
      MemLp f 2 (domain D n) ∧ cost (domain D n) f ≤ R := by
  obtain ⟨V,hV,hv⟩ := Removal.transfer ha ht hC j
  obtain ⟨J,hJ,hk⟩ := major_pair hD hl hu A B q
  refine ⟨V^2*J,?_⟩
  filter_upwards [hb,hs,hv,ht.ready] with i hi hs' hv' hr
  let E := pairer (L i).state (source L G H r w i)
  let Z := photo E ((X i).mode q) (domain D n)
  let f z := E ((X i).mode q z)
  have hm := hi.mem hD q
  have hf : MemLp f 2 (domain D n) := E.comp_memLp' hm
  refine ⟨hf,?_⟩
  have hx : Length.Return.Active (L i).state := by
    rw [ha.state]
    exact Length.Return.Active.band _
  have he : |E Z| ≤ V * Real.sqrt (cost (domain D n) f * J) := by
    refine hv' (observable Z) _ (Real.sqrt_nonneg _) ?_
    filter_upwards [hs'] with k hsk
    refine ⟨Schwarz.support E hm ((Quadrature.inside hD n).mono
      fun z hz => depends (X i) q fun l => hsk _ (hz l)),?_⟩
    have hc : ∀ x ∈ D, (X i).site x ∈ region s j i k := by
      intro x h
      exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Cut.box_subset
        ((Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)).trans (Removal.width_gap s j i))) (hsk x h)
    obtain ⟨hp,hp'⟩ := hk hi hx (compares_free hr.nonneg hc (n+n))
    exact first hD hm E hJ hp hp'
  have hf' := cost_nonneg (domain D n) f
  have he' : E Z = cost (domain D n) f := Schwarz.image E hm
  rw [he',abs_of_nonneg hf'] at he
  rcases hf'.eq_or_lt with h | h
  · exact h.symm.le.trans (mul_nonneg (sq_nonneg _) hJ)
  refine le_of_mul_le_mul_left ?_ h
  rw [← sq,mul_left_comm]
  exact (pow_le_pow_left₀ hf' he 2).trans_eq (by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hf' hJ)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean
end
