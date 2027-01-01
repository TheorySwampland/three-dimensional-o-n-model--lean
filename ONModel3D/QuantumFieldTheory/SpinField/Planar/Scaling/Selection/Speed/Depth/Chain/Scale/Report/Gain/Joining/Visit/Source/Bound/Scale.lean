module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Weight
import Mathlib.Tactic.Positivity

/-! One period dilation brings every point in a compact configuration set into the local cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Layout

open Filter MeasureTheory Finset Network Network.Flow
open Critical (Spacing)
open Slot (Local price point)
open Packing (Points cube)
open QFTInfra.Foundation (Point Config)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q d : ℝ} {k : ℕ}
    (g : Layout F u q) (η : Wide) (c : Fin k → Fin 2)

open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

include g in
theorem chart_scale {S : Set (Config 2 k)} (hs : IsCompact S) :
    ∃ b : Spacing, 1 ≤ b.val ∧ (∃ p : ℤ, b.val = F.period^p) ∧
      ∀ x ∈ S, Function.Injective x → Good q (b.val⁻¹ • x) := by
  obtain ⟨C,hC⟩ := hs.isBounded.exists_norm_le
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt F.period_gt).eventually_ge_atTop
    (C / q)).exists
  let b : Spacing := ⟨F.period^n,pow_pos F.period_pos _⟩
  refine ⟨b,one_le_pow₀ F.period_gt.le,⟨n,by rw [zpow_natCast]⟩,?_⟩
  intro x hx hi
  refine good _ (fun i j he => hi ?_) (fun i => ?_)
  · exact (smul_right_injective _ (inv_ne_zero b.property.ne')) he
  change ‖b.val⁻¹ • x i‖ ≤ q
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr b.property).le,
    inv_mul_le_iff₀ b.property]
  exact ((norm_le_pi_norm x i).trans (hC x hx)).trans ((div_le_iff₀ g.inner).mp hn)

theorem majorant_local (h : Admissible F η d) {S : Set (Config 2 k)} (hs : IsCompact S) :
    ∃ b : Spacing, 1 ≤ b.val ∧ (∃ p : ℤ, b.val = F.period^p) ∧
      Integrable (fun x : Config 2 k => g.majorant η c d (b.val⁻¹ • x)) ∧
      ∀ᵐ x : Config 2 k, x ∈ S → Function.Injective x ∧ Good q (b.val⁻¹ • x) := by
  obtain ⟨b,hb,hp,ht⟩ := g.chart_scale hs
  refine ⟨b,hb,hp,(g.majorant_integrable η c h).comp_smul (inv_pos.mpr b.property).ne',?_⟩
  filter_upwards [ae_injective_config k] with x hx hs'
  exact ⟨hx,ht x hs' hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Layout
end
