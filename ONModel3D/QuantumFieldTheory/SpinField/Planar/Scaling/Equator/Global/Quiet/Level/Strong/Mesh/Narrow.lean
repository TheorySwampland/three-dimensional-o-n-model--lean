module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Hull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At fixed positive separation the ordinary pole terms tend to zero
uniformly. Integrability of the entire pole then only requires a bound
on the conditional reading at each source strength. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter MeasureTheory Real Set
open Loop (patch Weight)
open Loop.Time
open Loop.Ratio (radius)
open Physical (north south core hull)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {M : Set ℂ → VonNeumannAlgebra H} {K b ε δ Δ : ℝ}
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ}

theorem Estimates.relax (h : Estimates x M K b ε) (he : ε ≤ δ) : Estimates x M K b δ where
  ordinary ho hp hg X hf hx := (h.ordinary ho hp hg X hf hx).trans he
  comparison ho hp hq hd hd' ha hi ht hi' ht' X hf hx :=
    (h.comparison ho hp hq hd hd' ha hi ht hi' ht' X hf hx).trans (add_le_add he he)

theorem Narrow.fixed (h : Narrow G ξ F Δ) (hΔ : Δ < 3)
    (hk : 0 < K) (hb : 0 < b) (hb' : b ≤ 1) (he : 0 < ε) :
    ∀ᶠ T in atTop, Estimates (ξ T) (planeNet G.net) K b ε := by
  have hm := tendsto_rpow_atTop (show 0 < 1/(3-Δ) from one_div_pos.mpr (sub_pos.mpr hΔ))
  have hg := (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/2 by norm_num)).comp hm
  have hd := (hm.atTop_mul_const hb).inv_tendsto_atTop
  filter_upwards [h K (1/2) hk (by constructor <;> norm_num) 1,
    hg.eventually_lt_const hb,hd.eventually_lt_const he] with T hT hl hδ
  refine (hT b hl.le hb').relax ?_
  rw [pow_one,one_div]
  exact hδ.le

theorem Narrow.pole_estimates (h : Narrow G ξ F Δ) (hΔ : Δ < 3) (he : 0 < ε) :
    ∀ᶠ T in atTop, Estimates (ξ T) (planeNet G.net) 48 (1/200) ε :=
  h.fixed hΔ (by norm_num) (by norm_num) (by norm_num) he

variable [TopologicalSpace.SeparableSpace H]
    {τ : ℕ → ℝ} {V : Filter Light.Index} (q : Lower.Source G τ V)
    {η : ℝ × ℝ → ℝ}

include q in
theorem Narrow.pole (h : Narrow G ξ F Δ) (hΔ : Δ < 3)
    (hn : ∀ T, ‖ξ T‖ = 1) (hw : Weight η) (hη : tsupport η ⊆ patch)
    (hc : ∀ᶠ T in atTop, ∃ C : ℝ, ∀ᵐ z : ℝ × ℝ, z ∈ patch →
      (info (ξ T) (placed (planeNet G.net) (orbit z)) (Physical.outer (radius z))
        (Physical.inner (radius z))).toReal ≤ C) : Tip.Pole η G ξ F Δ := by
  unfold Tip.Pole
  filter_upwards [h.pole_estimates hΔ zero_lt_one,hc] with T hT ht
  obtain ⟨C,hC⟩ := ht
  exact hT.pole_integrable (hn T) ⟨q.planar,q.circles⟩ hw hη le_rfl (by norm_num) le_rfl
    (Refined.Dual.hull_exact q) hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
