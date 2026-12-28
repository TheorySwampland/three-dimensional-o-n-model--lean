module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Sorted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Walk

/-! A finite ordinary-walk estimate implies the integrable bridge
estimate for the actual infinite-volume white table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum twoPoint)
open Ramp (Panel Rate Gap Ready)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open scoped ENNReal

variable {C D ν K : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}

/-- The two bridge fields of a ramp trial. The inputs use only
ordinary walks in finite free boxes, before the white observations.
The random support, weights and revealed sites may be dependent. -/
theorem trial_of_walk (a : Calibration μ D C ν) (d : Rate) (q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {r : ℕ} {J U : Finset Site} (g : Gap c r J),
      Ready d r g.width N →
      ∀ {L R : Panel}, L.Fits g.left.band (N^(96*d.p)) →
      R.Fits g.right.band (N^(96*d.p)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω)
        (Y : Ω → Panel) (A : Ω → Finset Site),
      U ⊆ g.middle → (∀ t, (Y t).Fits U (N^d.p)) → (∀ t, A t ⊆ U) →
      (∀ i, Measurable (fun t => (Y t).weight i)) →
      (∀ i, MeasurableSet {t | i ∈ (Y t).support}) →
      (∀ i, MeasurableSet {t | i ∈ A t}) →
      (∀ t, ∃ F : Finset (Site × Site), J ∪ A t = F.biUnion rect ∧ (F.card : ℝ) ≤ N^q) →
      (∃ᶠ Λ : Finset Site in atTop, ∀ x y : ↥Λ, x.val ∈ g.left.band → y.val ∈ g.right.band →
        Walk.averaged ρ (fun t => J ∪ A t) x y ≤
          ENNReal.ofReal (K / N^(exponent d.p q)) * ENNReal.ofReal (twoPoint μ (y.val-x.val))) →
      Integrable (fun t => g.cross (Ramp.White.table a.free (boxSum μ r)) L R (Y t) (A t))
        ρ.toMeasure ∧
      (∫ t, g.cross (Ramp.White.table a.free (boxSum μ r)) L R (Y t) (A t) ∂ρ.toMeasure) ≤
        d.C / N^d.α := by
  filter_upwards [trial_mean a d q hk,eventually_ge_atTop (8:ℝ)] with N h hn
  intro c r J U g hg L R hl hu Ω inst ρ Y A hi hv ha hw hy hs ho hb
  have hf := cross_integrable a.free g ρ Y A hi (fun t => (hv t).1) ha hl.1 hu.1 hw hy hs
  refine ⟨hf,h g hg hl hu ρ Y A hi hv ha ho ?_ hf⟩
  have hm (i) : MeasurableSet {t | i ∈ J ∪ A t} := by
    by_cases h : i ∈ J
    · simp [h]
    simpa only [mem_union, h, false_or] using hs i
  refine (hb.and_eventually (eventually_ge_atTop (move c (box (2*r))))).mono
    fun Λ hΛ => ?_
  exact Mean.of_walk a.free hm (ready d g hn hg).1 (by positivity)
    (band_cover g.left) (band_cover g.right) hΛ.2 hΛ.1

/-- In a full seven-radius window the constant in the normalized
mean changes by the sixth power of four. -/
theorem Mean.seven {Λ U V : Finset Site} {c : Site} {r : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω} {A : Ω → Finset Site}
    {P : ℝ} (hμ : IsFreeBoundaryState betaChi μ)
    (h : ∀ x, MeasurableSet {t | x ∈ A t}) (hr : 1 ≤ r) (hp : 0 ≤ P)
    (hu : U ⊆ move c (box (7*r))) (hv : V ⊆ move c (box (7*r)))
    (ht : move c (box (20*r)) ⊆ Λ)
    (hb : ∀ x y : ↥Λ, x.val ∈ U → y.val ∈ V → Walk.averaged ρ A x y ≤
      ENNReal.ofReal P * ENNReal.ofReal (twoPoint μ (y.val-x.val))) :
    Mean μ ρ U V A Λ r (4096 * P) := by
  have hu' : move c (box (7*r)) ⊆ move c (box (2*(4*r))) := by
    intro x hx
    refine in_cube.mpr ((in_cube.mp hx).trans ?_)
    exact_mod_cast (show 7*r ≤ 2*(4*r) by omega)
  have hv' : move c (box (2*(4*r))) ⊆ move c (box (20*r)) := by
    intro x hx
    refine in_cube.mpr ((in_cube.mp hx).trans ?_)
    exact_mod_cast (show 2*(4*r) ≤ 20*r by omega)
  have hm := Mean.of_walk hμ h (show 1 ≤ 4*r by omega) hp (hu.trans hu') (hv.trans hu')
    (hv'.trans ht) hb
  refine ⟨hm.finite,hm.bound.trans_eq ?_⟩
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
