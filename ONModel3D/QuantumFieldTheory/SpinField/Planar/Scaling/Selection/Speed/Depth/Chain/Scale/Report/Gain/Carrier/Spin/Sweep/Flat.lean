module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Edge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Edge
import Mathlib.Tactic.Positivity

/-! A slow solution whose residual vanishes at every fixed position
has a constant limit on the full line. The limit is allowed to vanish. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset Real
open Recursion (Moving Rigid)
open scoped Topology

variable {σ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : σ → ℕ} {M : σ → ℤ → ℕ → E →L[ℝ] E} {M₀ : ℕ → E →L[ℝ] E}
    {c C γ : ℝ} {a : σ → ℤ → E} {A ρ : σ → ℝ}

theorem flat_limit {U : Ultrafilter σ} (h : Moving (U:Filter σ) K M M₀ c C)
    (hγ : 0 ≤ γ) (hc : γ < c) (hr : Rigid M₀ γ)
    (hA : ∀ᶠ s in (U:Filter σ), 0 < A s)
    (ha : ∀ᶠ s in (U:Filter σ), ∀ j : ℤ, j.natAbs ≤ K s → ‖a s j‖ ≤ A s*exp (γ*j.natAbs))
    (he : ∀ j : ℤ, ∃ D > (0:ℝ), ∀ᶠ s in (U:Filter σ), ‖Recursion.residual K M a s j‖ ≤ D*ρ s)
    (hρ : Tendsto (fun s => ρ s/A s) (U:Filter σ) (𝓝 0)) :
    ∃ v : E, ∀ j : ℤ, Tendsto (fun s => (A s)⁻¹ • a s j) (U:Filter σ) (𝓝 v) := by
  let b (s : σ) := Recursion.scaled (K s) (a s) 0 (A s)
  have hroom (j : ℤ) := h.growing.eventually (eventually_ge_atTop j.natAbs)
  have hsize (m : ℤ) : ∀ᶠ s in (U:Filter σ), ∀ i < m, ‖b s i‖ ≤ exp (γ*i.natAbs) := by
    filter_upwards [ha,hA,hroom m] with s hs ha' hm i hi
    simp only [b,Recursion.scaled,zero_add]
    split_ifs
    · rw [norm_zero]
      exact exp_nonneg _
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha').le,inv_mul_le_iff₀ ha']
    exact hs _ (by omega)
  have hlim (m : ℤ) : ∃ x, Tendsto (fun s => b s m) (U:Filter σ) (𝓝 x) := by
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:E) (exp (γ*m.natAbs))).ultrafilter_le_nhds
      (U.map fun s => b s m) (by
        refine le_principal_iff.mpr ?_
        change ∀ᶠ s in (U:Filter σ), b s m ∈ Metric.closedBall (0:E) (exp (γ*m.natAbs))
        filter_upwards [hsize (m+1)] with s hs
        exact mem_closedBall_zero_iff.mpr (hs m (by omega)))
    exact ⟨x,hx⟩
  choose v hv using hlim
  have hvb (m : ℤ) : ‖v m‖ ≤ exp (γ*m.natAbs) :=
    le_of_tendsto (hv m).norm ((hsize (m+1)).mono fun _ hs => hs m (by omega))
  have heq (m : ℤ) : v m = ∑' l : ℕ, M₀ l (v (m-1-l)) := by
    have ht := Recursion.kernel_limit h hγ hc (n := fun _ => 0) (b := b) (v := v) m
      (by simp only [zero_add]; exact hroom m) (hsize m) (fun i _ => hv i)
    simp only [zero_add] at ht
    obtain ⟨D,_,hD⟩ := he m
    have ht' := hρ.const_mul D
    rw [mul_zero] at ht'
    refine sub_eq_zero.mp (tendsto_nhds_unique ((hv m).sub ht) (squeeze_zero_norm' ?_ ht'))
    filter_upwards [hroom m,hA,hD] with s hm ha' hs
    have hsum := Recursion.scaled_sum (K := K s) (M s m) (a s) 0 (A s) m
    simp only [zero_add] at hsum
    unfold b
    rw [hsum,Recursion.scaled,zero_add,ite_eq_right (by omega),← smul_sub,
      norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha').le,div_eq_inv_mul,mul_left_comm D]
    exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr ha'.le)
  refine ⟨v 0,fun j => ?_⟩
  rw [← hr v hvb heq j]
  refine (hv j).congr' ?_
  filter_upwards [hroom j] with s hs
  unfold b
  rw [Recursion.scaled,zero_add,ite_eq_right (by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
end
