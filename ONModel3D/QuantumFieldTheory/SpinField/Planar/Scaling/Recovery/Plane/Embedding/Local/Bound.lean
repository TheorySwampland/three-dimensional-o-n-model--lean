module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded truncations of the spin prediction of a compact test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local

open Critical Scaling Strong Filter MeasureTheory
open Scaling.Equator.Loop.Time
open Scaling.Equator.Contact.Outer.Entry.Reveal (seen seen_le)
open Scaling.Equator.Plane (block mem_block)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open Hole (Reading)
open Separation.Transfer (Square)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
variable [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

omit [IsProbabilityMeasure ρ] in
private theorem sample_gap {s : Ξ → Ω} (hs : MeasurePreserving s ρ ν.toMeasure)
    {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y) :
    (∫ ξ, (X (s ξ) - Y (s ξ))^2 ∂ρ) = ∫ σ, (X σ - Y σ)^2 ∂ν.toMeasure := by
  have hm : Measurable (fun σ => (X σ - Y σ)^2) := (hx.sub hy).pow_const 2
  rw [← hs.map_eq,integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable]

private theorem measurable_value (r : Reading) : Measurable r.value := by
  have hm : Measurable (readPattern r.s) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : Scaling.Equator.Plane.Bit)
  exact (measurable_of_countable r.f).comp (hm.comp Scaling.Equator.Plane.measurable_word)

theorem by_predictions (x : space μ) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ))
    {Y : ℕ → Ω → ℝ} (hy : ∀ n, Measurable (Y n)) (hb : ∀ n σ, |Y n σ| ≤ 1)
    (hc : Square ρ (fun n => ν.toMeasure[Y n | face] ∘ π n) (X ∘ G))
    (h : ∀ ε > (0:ℝ), ∃ A : ℕ → Finset Sweep.Site,
      Light.Plane.Framed V t (fun n _ => A n) ∧
      ∀ᶠ n in atTop, (∫ σ, ((ν.toMeasure[Y n | seen (A n)]) σ -
        (ν.toMeasure[Y n | face]) σ)^2 ∂ν.toMeasure) ≤ ε) :
    magnetic r hν hS ha hl hn hu hv ht he x ∈
      Light.Plane.physical hν hv (ht.mono_left hu) := by
  refine member r hν hS ha hl hn hu hv ht he x hx fun ε hε => ?_
  have hd : 0 < ε/9 := by positivity
  obtain ⟨A,hA,hg⟩ := h _ hd
  choose b k hk herr using fun n => approximate ν (hy n) (hb n) (A n) hd
  refine ⟨A,b,fun i j hj => (mem_block.mp (hk i ▸ hj)).1,hA,?_⟩
  filter_upwards [hg,hc.limit.eventually_lt_const hd] with n hn hn'
  let P := ν.toMeasure[Y n | seen (A n)]
  let Q := ν.toMeasure[Y n | face]
  have hp : Measurable P :=
    (stronglyMeasurable_condExp.mono (seen_le (A n))).measurable
  have hq : Measurable Q := (stronglyMeasurable_condExp.mono face_le).measurable
  have hY : MemLp (Y n) 2 ν.toMeasure := MemLp.of_bound
    (hy n).aestronglyMeasurable 1 (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hb n σ))
  have hp' : MemLp P 2 ν.toMeasure := hY.condExp one_le_two
  have hw : MemLp (b n).value 2 ν.toMeasure :=
    MemLp.of_bound (measurable_value _).aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le ((b n).le_one _))
  have h₁ := (sample_gap (r.mesh n) (measurable_value (b n)) hp).trans_lt (herr n)
  have h₂ := (sample_gap (r.mesh n) hp hq).trans_le hn
  refine (Strong.Coupling.chain (hw.comp_measurePreserving (r.mesh n))
    (hp'.comp_measurePreserving (r.mesh n)) (hc.varying n) hc.fixed).trans ?_
  simp only [Function.comp_apply] at hn' ⊢
  unfold Q at h₂
  linarith only [h₁,h₂,hn']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local
end
