module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One constant and one neighborhood for the low tests and the two propagation gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped InnerProductSpace

variable {I ι : Type*} [Fintype ι] {l : Filter I} {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {T D₀ D₁ : ∀ i, H i →L[ℝ] H i} {v : ∀ i, H i} {P : ∀ i, Submodule ℝ (H i)}
    {f g : ∀ i, ι → H i} {B : ∀ i, (ι → ℝ) →L[ℝ] H i}
    {q q₀ θ θe M L ε : ℝ}

theorem tolerance (hq : q₀ < q) (hm : 0 ≤ M) : ∃ ε : ℝ, 0 < ε ∧ q₀ + M * ε ≤ q := by
  let ε := (q - q₀) / (M+1)
  have h : 0 < ε := div_pos (sub_pos.mpr hq) (by positivity)
  have he : ε * (M+1) = q-q₀ := div_mul_cancel₀ _ (by positivity)
  exact ⟨ε,h,by linarith only [h,he]⟩

theorem uniform (hq : q < 1) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hε : 0 ≤ ε) (he : q₀ + M*ε ≤ q)
    (hs : ∀ᶠ i in l, Symmetric (T i)) (hv : ∀ᶠ i in l, T i (v i) = v i)
    (hp : ∀ᶠ i in l, ∀ x ∈ P i, T i x ∈ P i)
    (hk : ∀ᶠ i in l, Kills (D₀ i) (v i) ⊤) (hk' : ∀ᶠ i in l, Kills (D₁ i) (v i) (P i))
    (hd : ∀ᶠ i in l, ‖T i - D₀ i‖ ≤ θ) (hd' : ∀ᶠ i in l, ‖T i - D₁ i‖ ≤ θe)
    (ht : ∀ᶠ i in l, ‖T i - (B i).comp (probe (g i))‖ ≤ q₀)
    (hb : ∀ᶠ i in l, ‖B i‖ ≤ M) (hf : ∀ᶠ i in l, ∀ j, ‖g i j - f i j‖ ≤ ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in l, Estimate (T i) (v i) (P i) (f i) q θ θe L C := by
  let C := M*L/(1-q) + 1
  have h : C*(1-q) = M*L + (1-q) := by
    unfold C
    rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr hq).ne',one_mul]
  have hc : 1 ≤ C := le_add_of_nonneg_left (div_nonneg (mul_nonneg hm hl) (sub_pos.mpr hq).le)
  refine ⟨C,hc,?_⟩
  filter_upwards [hs,hv,hp,hk,hk',hd,hd',ht,hb,hf] with i hs hv hp hk hk' hd hd' ht hb hf
  exact build hs hv hp hk hk' hd hd' (bounded_remainder ht hb hε hf he) hb hl hc
    (by linarith only [h,hq])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
