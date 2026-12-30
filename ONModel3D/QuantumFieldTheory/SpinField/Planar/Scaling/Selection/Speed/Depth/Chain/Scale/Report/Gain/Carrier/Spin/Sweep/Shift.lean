module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Detect
import Mathlib.Tactic.Positivity

/-! After normalization the finite responses at two translated
centers converge to the same vector. The estimates only use the
coefficient bound on the original, unshifted window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Asymptotics Real
open Recursion (Moving Rigid)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor (Kernel response scale)
open scoped Topology

variable {σ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Filter σ}
    {x z : σ → X} {A ρ : σ → ℝ}

private theorem scaled_zero (hx : x =O[F] ρ) (hρ : Tendsto (fun s => ρ s/A s) F (𝓝 0)) :
    Tendsto (fun s => (A s)⁻¹ • x s) F (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := hx.exists_pos
  have ht := hρ.norm.const_mul C
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hb.bound] with s hs
  rw [norm_smul,div_eq_inv_mul,norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K T : σ → ℕ} {J L : σ → ℕ → ℕ → E →L[ℝ] X} {H : ℕ → ℕ → E →L[ℝ] X}
    {c C d D δ B γ : ℝ} {a : σ → ℤ → E}

def recenter (k : ℕ) (a : ℤ → E) (t j : ℤ) : E :=
  if (t+j).natAbs ≤ k then a (t+j) else 0

variable [CompleteSpace X]

theorem shifted_limit (hK : Tendsto K F atTop) (h : Kernel F T L H c C)
    (hγ : 0 ≤ γ) (hc : γ < c) (t : ℤ)
    (hA : ∀ᶠ s in F, 0 < A s ∧ ∀ j : ℤ, j.natAbs ≤ K s → ‖a s j‖ ≤ A s*exp (γ*j.natAbs))
    {v : E} (hv : ∀ j : ℤ, Tendsto (fun s => (A s)⁻¹ • a s j) F (𝓝 v)) :
    Tendsto (fun s => (A s)⁻¹ • response (T s) (L s) (recenter (K s) (a s) t)) F
      (𝓝 (Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.law H v)) := by
  let b (s) (j : ℤ) := (A s)⁻¹ • recenter (K s) (a s) t j
  have hb : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ T s → ‖b s j‖ ≤ exp (γ*t.natAbs)*exp (γ*j.natAbs) := by
    filter_upwards [hA] with s hs j _
    unfold b recenter
    split_ifs with hj
    · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs.1).le,inv_mul_le_iff₀ hs.1]
      exact (hs.2 _ hj).trans (mul_le_mul_of_nonneg_left (Recursion.shift_price hγ _ _) hs.1.le)
    · rw [smul_zero,norm_zero]
      positivity
  have ht (j : ℤ) : Tendsto (fun s => b s j) F (𝓝 v) := by
    refine (hv (t+j)).congr' ?_
    filter_upwards [hK.eventually (eventually_ge_atTop (t+j).natAbs)] with s hs
    unfold b
    rw [recenter,ite_eq_left hs]
  exact (h.read hγ hc (Real.exp_nonneg _) hb ht).congr fun s => scale _ _ _ _

variable [FiniteDimensional ℝ E]
    {M : σ → ℤ → ℕ → E →L[ℝ] E} {M₀ : ℕ → E →L[ℝ] E}

theorem coherent (hm : Moving F K M M₀ d D) (hr : Rigid M₀ γ)
    (hγ : 0 ≤ γ) (hd : γ < d) (hB : 0 < B)
    (hρ : ∀ᶠ s in F, 0 < ρ s)
    (ha : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s → ‖a s j‖ ≤ B*(‖x s‖+ρ s)*exp (γ*j.natAbs))
    (he : ∀ j : ℤ, ∃ R > (0:ℝ), ∀ᶠ s in F, ‖Recursion.residual K M a s j‖ ≤ R*ρ s)
    (hJ : Kernel F K J H c C) (hL : Kernel F T L H c C) (hc : γ < c)
    (t : ℤ) (hx : (fun s => x s-response (K s) (J s) (a s)) =O[F] ρ)
    (hz : (fun s => z s-response (T s) (L s) (recenter (K s) (a s) t)) =O[F] ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ᶠ s in F, ‖z s - x s‖ ≤ ε*‖x s‖+R*ρ s := by
  refine small_of_normalized (Y := fun s => z s-x s) (x := fun s => ‖x s‖)
    hB (.of_forall fun _ => norm_nonneg _) hρ ?_ ε hε
  intro U hU A hA hρ'
  have ha' : ∀ᶠ s in (U:Filter σ), ∀ j : ℤ, j.natAbs ≤ K s →
      ‖a s j‖ ≤ A s * exp (γ*j.natAbs) := by
    filter_upwards [hA,ha.filter_mono hU] with s hs hu j hj
    exact (hu _ hj).trans (mul_le_mul_of_nonneg_right hs.2 (Real.exp_nonneg _))
  have he' (j : ℤ) : ∃ R > (0:ℝ), ∀ᶠ s in (U:Filter σ),
      ‖Recursion.residual K M a s j‖ ≤ R*ρ s := by
    obtain ⟨R,hR,h⟩ := he j
    exact ⟨R,hR,h.filter_mono hU⟩
  have hpos := hA.mono fun _ h => h.1
  obtain ⟨v,hv⟩ := flat_limit (hm.mono hU) hγ hd hr hpos ha' he' hρ'
  have h₁ := (scaled_zero (hx.mono hU) hρ').add
    ((hJ.mono hU).normalized hγ hc (hpos.and ha') hv)
  have h₂ := (scaled_zero (hz.mono hU) hρ').add
    (shifted_limit (hm.mono hU).growing (hL.mono hU) hγ hc t (hpos.and ha') hv)
  have ht := (h₂.sub h₁).norm
  simp only [sub_self,norm_zero,smul_sub,sub_add_cancel] at ht
  refine ht.congr' ?_
  filter_upwards [hpos] with s hs
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
