module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.More.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Family
import ONModel3D.StatisticalMechanics.GibbsLimit

/-! # Annular variation with a common exponent and an explicit probe count -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid.More

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Mesh Mesh.Root
open Mesh.Root.Block
open QFTInfra.Foundation Height.Distance
open scoped Classical

open Posterior

variable {ν : Grid.Law} {W : Grid.Window} {k : ℕ} {m D C ε ξ : ℝ}

theorem uniform_aux (q : ℕ) (hν : IsFreeBoundaryState betaChi ν)
    (hc : Probe.Exceptions ε C) (hs : SparseControl ν ε ξ)
    (hD : 0 < D) (hdm : D ≤ m) (hm : 20 ≤ m)
    (he : LocalEstimate ν k W D m ξ) :
    Uniform q ν W k D (Block.rate m) (max 1 (Block.price C (additional q))) := by
  obtain ⟨ℓ₀,hℓ₀⟩ := eventually_atTop.1 he
  refine ⟨ℓ₀,max 1 (1000 * Block.span m),?_⟩
  intro M hM I _ N hk hd r ω b hℓ j T S c R hR hR' h A B hA hB
  have h₁ : 1 ≤ m := by linarith only [hm]
  have h₂ : 1 ≤ N.length b := by linarith [N.length_four b]
  have hr := spans h₁ h₂ (le_trans (le_max_right _ _) hM) hR hR'
  have hw := (rounded_width h₁ h₂).1
  have hb := (mul_le_mul_of_nonneg_right hm (N.length_pos b).le).trans hw
  obtain ⟨bad,U,hbad,f⟩ := h.display hb hr.ample
  have hx : N.length b * N.D ≤ width ⌊m * N.length b⌋₊ := by
    rw [hd,mul_comm]
    exact (mul_le_mul_of_nonneg_right hdm (N.length_pos b).le).trans hw
  have hp : A ⊆ region c ⌊m * N.length b⌋₊ (core (count ⌊m * N.length b⌋₊ R)) :=
    fun x hx => core_contains hr.ample c (hA x hx)
  have hq : Disjoint B (region c ⌊m * N.length b⌋₊ (interior (count ⌊m * N.length b⌋₊ R))) :=
    Finset.disjoint_left.mpr fun x hx =>
      fun hm => outside_interior hr.ample c (not_le.mpr (hB x hx)) hm
  have h₃ : 0 < N.D := hd.symm ▸ hD
  have hl := f.average (free_isGibbs hν) hc hs hp hq h₃ hx
    (fun v hv hv' => hℓ₀ (N.length b) hℓ N hk hd r ω b rfl j (U v) c v (f.coverage v hv hv'))
  have h₄ : 1 ≤ M := (le_max_left _ _).trans hM
  refine hl.trans ((price_bound hc.positive h₄ hbad hr.below hr.above).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (zero_le_one.trans h₄) _))
    (Real.exp_pos _).le


/-- Both the annulus width and the sample span can use the same
threshold for all frames and all samples on this grid. -/
theorem Uniform.eventually_estimated {q : ℕ} {a P : ℝ} (h : Uniform q ν W k D a P) :
    ∃ ℓ₀ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (N : Nets), N.k = k → N.D = D →
      ∀ b : Bool, ℓ₀ ≤ N.length b →
        Estimated q N b ν W M (P * M ^ (3 : ℝ) * Real.exp (-(a * M))) := by
  obtain ⟨ℓ₀,M₀,h⟩ := h
  exact ⟨ℓ₀,M₀,fun M hM N hk hD b hℓ _ _ r ω => h M hM N hk hD r ω b hℓ⟩

theorem Uniform.pair {a P : ℝ} (h : Uniform 2 ν W k D a P) : Block.Uniform ν W k D a P := by
  obtain ⟨ℓ₀,M₀,h⟩ := h
  refine ⟨ℓ₀,M₀,?_⟩
  intro M hM I _ N hk hD r ω b hℓ j T S c R hR hR' hl
  exact h M hM N hk hD r ω b hℓ j T S c R hR hR'
    ⟨hl.comparable,hl.inside,hl.distinct,hl.full,hl.measurable,hl.ordinary,hl.few,hl.extra⟩

/-- Choose the common geometry and exponential rate before the number
of probes is specified. Only the prefactor reflects that number. -/
theorem uniform_fixed (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hl : ∀ ξ : ℝ, 0 < ξ → ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ),
        LocalEstimate ν k (Grid.Window.standard k hk) D m ξ) :
    ∃ (D a : ℝ) (P : ℕ → ℝ), 0 < D ∧ 0 < a ∧ (∀ q, 1 ≤ P q) ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ), ∀ q : ℕ,
        Uniform q ν (Grid.Window.standard k hk) k D a (P q) := by
  obtain ⟨ε,C,he⟩ := Probe.exceptions
  obtain ⟨ξ,hξ,hs⟩ := Block.sparseControl hν ht he.small
  obtain ⟨m,D,hm,hD,hDm,hk⟩ := hl ξ hξ
  refine ⟨D,Block.rate m,fun q => max 1 (Block.price C (additional q)),hD,
    Block.rate_pos (hD.trans_le hDm),fun _ => le_max_left _ _,?_⟩
  filter_upwards [hk] with k h k₀ q
  exact uniform_aux q hν he hs hD hDm (by linarith only [hm]) (h k₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid.More
end
