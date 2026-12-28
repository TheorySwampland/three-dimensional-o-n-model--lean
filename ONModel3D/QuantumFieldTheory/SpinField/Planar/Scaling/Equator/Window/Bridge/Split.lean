module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Reading
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-! At fixed exact spins and Gaussian output, exchange the
unobserved spins of one component in two copies. The product of
Gaussian densities is unchanged for arbitrary repeated readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
open StatisticalMechanics.FixedCenter.Five
variable {K : Type} [Fintype K]

/-- No active edge has unobserved endpoints on opposite sides of U. -/
@[expose] def Split (g : NonGaussian.Bridge.Graph I E) (D U : Finset I) : Prop :=
  ∀ e, g.coupling e = 0 ∨
    (g.left e ∈ D ∨ g.left e ∈ U) ∧ (g.right e ∈ D ∨ g.right e ∈ U) ∨
    (g.left e ∈ D ∨ g.left e ∉ U) ∧ (g.right e ∈ D ∨ g.right e ∉ U)

namespace Split

variable {g : NonGaussian.Bridge.Graph I E} {D U : Finset I}
    (ξ : I → Spin 2) (A : Channel I K) (y : K → ℝ)

omit [Fintype I] in
theorem exchange {a : I} (ha : a ∈ D ∨ a ∈ U) (σ τ : I → Spin 2) :
    splice D (splice U σ τ) ξ a = splice D τ ξ a := by
  rcases ha with h|h <;> simp [splice,h]

omit [Fintype I] in
theorem keep {a : I} (ha : a ∈ D ∨ a ∉ U) (σ τ : I → Spin 2) :
    splice D (splice U σ τ) ξ a = splice D σ ξ a := by
  rcases ha with h|h <;> simp [splice,h]

omit [Fintype I] in
theorem product_density (h : Split g D U) (σ τ : I → Spin 2) :
    density g 1 (splice D (splice U σ τ) ξ) * density g 1 (splice D (splice U τ σ) ξ) =
    density g 1 (splice D σ ξ) * density g 1 (splice D τ ξ) := by
  rw [density,density,density,density,← Real.exp_add,← Real.exp_add,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  rcases h e with he|⟨hl,hr⟩|⟨hl,hr⟩
  · simp [NonGaussian.Bridge.Graph.weaken,he]
  · rw [exchange ξ hl,exchange ξ hr,exchange ξ hl,exchange ξ hr, add_comm]
  rw [keep ξ hl,keep ξ hr,keep ξ hl,keep ξ hr]

omit [Fintype I] in
theorem product_pdf (D U : Finset I) (σ τ : I → Spin 2) :
    Heat.pdf 1 (A.signal (splice D (splice U σ τ) ξ)) y *
      Heat.pdf 1 (A.signal (splice D (splice U τ σ) ξ)) y =
    Heat.pdf 1 (A.signal (splice D σ ξ)) y * Heat.pdf 1 (A.signal (splice D τ ξ)) y := by
  rw [Heat.pdf, Heat.pdf, Heat.pdf, Heat.pdf, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Channel.signal,coord]
  by_cases hk : A.atSite k ∈ U
  · simp only [exchange ξ (D := D) (Or.inr hk)]
    rw [mul_comm]
  simp only [keep ξ (D := D) (Or.inr hk)]

omit [Fintype I] in
theorem product_full (h : Split g D U) (σ τ : I → Spin 2) :
    A.full g y (splice D (splice U σ τ) ξ) * A.full g y (splice D (splice U τ σ) ξ) =
    A.full g y (splice D σ ξ) * A.full g y (splice D τ ξ) := by
  unfold Channel.full
  rw [mul_mul_mul_comm, product_density ξ h, product_pdf ξ A y, mul_mul_mul_comm]


/-- The conditional joint prediction factors across separated
regions, with no restriction on the field or on fixed boundary spins. -/
theorem factor (h : Split g D U) {a b : I} (ha : a ∈ U) (hb : b ∉ U) (i j : Fin 2) :
    A.forecast g D ξ y (fun σ => coord i a σ * coord j b σ) =
      A.forecast g D ξ y (coord i a) * A.forecast g D ξ y (coord j b) := by
  let X (η : I → Spin 2) := coord i a (splice D η ξ)
  let Y (η : I → Spin 2) := coord j b (splice D η ξ)
  let W (η : I → Spin 2) := A.full g y (splice D η ξ)
  let f (p : (I → Spin 2) × (I → Spin 2)) := X p.1 * Y p.1 * W p.1 * W p.2
  have hc : Continuous (fun η => splice D η ξ) :=
    (continuous_splice D).comp (continuous_id.prodMk continuous_const)
  have hw : Continuous W := (A.full_at g y).comp hc
  have hx : Continuous X := (coord_cont i a).comp hc
  have hy : Continuous Y := (coord_cont j b).comp hc
  have hf : Continuous f := ((((hx.mul hy).mul hw).comp continuous_fst).mul (hw.comp continuous_snd))
  have he : (∫ η, X η * Y η * W η ∂LeeYang.prior I 2) * (∫ η, W η ∂LeeYang.prior I 2) =
      (∫ η, X η * W η ∂LeeYang.prior I 2) * (∫ η, Y η * W η ∂LeeYang.prior I 2) := by
    rw [mul_comm (∫ η, X η * W η ∂LeeYang.prior I 2),← integral_prod_mul,← integral_prod_mul]
    have hs := splice_preserving (N := 2) U
    refine Eq.trans ((congrArg (fun μ => ∫ p, f p ∂μ) hs.map_eq.symm).trans
      (integral_map hs.aemeasurable hf.aestronglyMeasurable)) ?_
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [f,X,Y,W]
    have hX : coord i a (splice D (splice U p.1 p.2) ξ) = coord i a (splice D p.2 ξ) := by
      rw [coord,coord,exchange ξ (Or.inr ha)]
    have hY : coord j b (splice D (splice U p.1 p.2) ξ) = coord j b (splice D p.1 ξ) := by
      rw [coord,coord,keep ξ (Or.inr hb)]
    rw [hX,hY,mul_assoc _ (A.full _ _ _), product_full ξ A y h]
    ring
  rw [A.forecast_eq,A.forecast_eq,A.forecast_eq,div_mul_div_comm]
  have hp := A.evidence_pos g D (ξ,y)
  rw [A.evidence_eq] at hp ⊢
  exact (mul_div_mul_right _ _ hp.ne').symm.trans (congrArg (· / _) he)

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
