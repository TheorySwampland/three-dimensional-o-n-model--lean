module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.More.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Pair

/-! One annulus estimate for each number of external marks. The net and
the exponent are chosen before the marks, uniformly in the temperature. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block
open MeasureTheory Critical NonGaussian Filter StatisticalMechanics
open Height.Distance
open Selection.Observation.Estimate.Discrete.Change.Rigid

variable {d : Design} {m C ε ξ θ a P : ℝ}

/-- Uniform separation of two groups of spins on the marked net. -/
def Uniform (d : Design) (q : ℕ) (a P θ : ℝ) : Prop :=
  ∃ ℓ₀ M₀ : ℝ, ∀ (β : ℝ) (ν : Grid.Law), Detect.Row β ν → ∀ M : ℝ, M₀ ≤ M →
    ∀ (N : Nets), N.k = d.k → N.D = d.height → ∀ b : Bool, ℓ₀ ≤ N.length b →
      N.length b * Thermal.m β ≤ θ →
      More.Estimated q N b ν d.window M (P * M^(3:ℝ) * Real.exp (-(a*M)))

theorem Uniform.pair (h : Uniform d 2 a P θ) :
    Detect.Mesh.Root.Block.Uniform d.window d.k d.height a P θ := by
  obtain ⟨ℓ₀,M₀,h⟩ := h
  refine ⟨ℓ₀,M₀,?_⟩
  intro β ν hν M hM I _ N hk hd r ω b hℓ hθ j T S c R hR hR' he
  exact h β ν hν M hM N hk hd b hℓ hθ r ω j T S c R hR hR'
    ⟨he.comparable,he.inside,he.distinct,he.full,he.measurable,he.ordinary,he.few,he.extra⟩

theorem uniform (q : ℕ) (hc : Mesh.Root.Probe.Exceptions ε C)
    (hs : ∀ (β : ℝ) (ν : Grid.Law), Detect.Row β ν → Detect.Mesh.Root.Block.SparseControl β ν ε ξ)
    (hD : 0 < d.height) (hdm : d.height ≤ m) (hm : 20 ≤ m)
    (he : Detect.Mesh.Root.Block.LocalEstimate d.k d.window d.height m ξ θ) :
    Uniform d q (Block.rate m) (max 1 (Block.price C (More.additional q))) θ := by
  obtain ⟨ℓ₀,hℓ₀⟩ := eventually_atTop.1 he
  refine ⟨ℓ₀,max 1 (1000 * Block.span m),?_⟩
  intro β ν hν M hM N hk hd b hℓ hθ I _ r ω j T S c R hR hR' h A B hA hB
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
  have hl := Detect.Mesh.Root.Block.Display.average f hν.gibbs hc (hs β ν hν) hp hq h₃ hx
    (fun v hv hv' => hℓ₀ (N.length b) hℓ β ν hν hθ N hk hd r ω b rfl j (U v) c v (f.coverage v hv hv'))
  have h₄ : 1 ≤ M := (le_max_left _ _).trans hM
  refine hl.trans ((price_bound hc.positive h₄ hbad hr.below hr.above).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (zero_le_one.trans h₄) _))
    (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
