module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Uniform

/-! Exponential separation in all rows from one local estimate. The
threshold for the local estimate precedes the design and the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block
open MeasureTheory Critical NonGaussian Filter StatisticalMechanics
open Height.Distance

variable {W : Grid.Window} {k : ℕ} {m D C ε ξ θ : ℝ}

/-- A far region has an exponentially small influence in every row, when
the mesh length is a small part of the correlation length. -/
def Uniform (W : Grid.Window) (k : ℕ) (D a P θ : ℝ) : Prop :=
  ∃ ℓ₀ M₀ : ℝ, ∀ (β : ℝ) (ν : Grid.Law), Row β ν → ∀ M : ℝ, M₀ ≤ M →
    ∀ {I : Type} [Fintype I] (N : Nets), N.k = k → N.D = D →
    ∀ (r : ℕ) (ω : Nets.Sample) (b : Bool), ℓ₀ ≤ N.length b → N.length b * Thermal.m β ≤ θ →
    ∀ (j : I → Nets.Label) (T : Finset I) (S : Profile → I × Fin 2 → Observable)
      (c : Site) (R : ℝ), M * N.length b / 131072 ≤ R → R ≤ 4 * M * N.length b →
    Layout N W ν r ω b j T S c R →
    ∀ A B : Finset Site, (∀ x ∈ A, ‖x-c‖ ≤ 3 * R) → (∀ x ∈ B, 40 * R < ‖x-c‖) →
    (∫ η, Height.Endpoint.tv ν (S (Height.level N.k N.D η)) A B ∂Height.law.toMeasure)
      ≤ P * M ^ (3 : ℝ) * Real.exp (-(a * M))

private theorem uniform_aux (hc : Probe.Exceptions ε C)
    (hs : ∀ (β : ℝ) (ν : Grid.Law), Row β ν → SparseControl β ν ε ξ)
    (hD : 0 < D) (hdm : D ≤ m) (hm : 20 ≤ m) (he : LocalEstimate k W D m ξ θ) :
    Uniform W k D (Block.rate m) (max 1 (price C additional)) θ := by
  obtain ⟨ℓ₀,hℓ₀⟩ := eventually_atTop.1 he
  refine ⟨ℓ₀,max 1 (1000 * span m),?_⟩
  intro β ν hν M hM I _ N hk hd r ω b hℓ hθ j T S c R hR hR' h A B hA hB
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
  have hl := Display.average f hν.gibbs hc (hs β ν hν) hp hq h₃ hx
    (fun v hv hv' => hℓ₀ (N.length b) hℓ β ν hν hθ N hk hd r ω b rfl j (U v) c v (f.coverage v hv hv'))
  have h₄ : 1 ≤ M := (le_max_left _ _).trans hM
  refine hl.trans ((price_bound hc.positive h₄ hbad hr.below hr.above).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (zero_le_one.trans h₄) _))
    (Real.exp_pos _).le

/-- The threshold for the local estimate precedes the system parameters. -/
theorem uniform (ht : Current.BoundedTwist) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {k : ℕ} {W : Grid.Window} {D m θ : ℝ},
      0 < D → D ≤ m → 20 ≤ m → LocalEstimate k W D m ξ θ →
      ∃ P : ℝ, 1 ≤ P ∧ 0 < Block.rate m ∧ Uniform W k D (Block.rate m) P θ := by
  obtain ⟨ε,C,hc⟩ := Probe.exceptions
  obtain ⟨ξ,hξ,hs⟩ := sparseControl ht hc.small
  refine ⟨ξ,hξ,?_⟩
  intro k W D m θ hD hdm hm he
  exact ⟨_,le_max_left _ _,rate_pos (hD.trans_le hdm),uniform_aux hc hs hD hdm hm he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
