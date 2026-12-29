module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strip.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Neighbour.Two
import Mathlib.Tactic.Ring

/-! # The fixed-row displacement estimate implies the strip test -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy Ultra
open Equator.Plane (block block_disjoint)
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open Frequency
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure Config}

/-- A uniform displacement bound for the finite digit operators in two
bounded regions separated by a signed coordinate gap. -/
def GapEstimate (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ (C K δ : ℝ) (j : Fin 2) (σ : ℝ), 0 < C → 0 < K → 0 < δ → (σ = 1 ∨ σ = -1) →
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in atTop,
      ∀ B E : Finset Sweep.Site,
        (∀ x ∈ B, ∀ k : Fin 2, |(x k : ℝ)| ≤ C * r) →
        (∀ y ∈ E, ∀ k : Fin 2, |(y k : ℝ)| ≤ C * r) →
        (∀ x ∈ B, ∀ y ∈ E, δ * r ≤ σ * ((y j : ℝ) - (x j : ℝ))) →
        ∀ T S, Edge.Fixed hν B K T → Edge.Fixed hν E K S → ∀ odd : Bool,
          ‖displaced (step hν) T S odd (order κ r) (Energy.ticks r s)‖ ≤
            K * K * Real.exp (-(order κ r : ℝ))

private theorem vanishes_of_norm_bound (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {r : ℕ → ℝ} (hr : Tendsto r U atTop) {s K : ℝ}
    {X Y : operators (family ν)}
    (h : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ i in U, ∀ odd : Bool,
      ‖displaced (step hν) (X.val i) (Y.val i) odd (order κ (r i)) (Energy.ticks (r i) s)‖ ≤
        K * K * Real.exp (-(order κ (r i) : ℝ))) :
    ∀ (u v : sections (family ν)) (odd : Bool),
      Vanishes (fun _ => step hν) U r s X Y u v odd := by
  intro u v odd
  obtain ⟨A, hA⟩ := u.property
  obtain ⟨D, hD⟩ := v.property
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  unfold Vanishes
  filter_upwards [h, self_mem_nhdsWithin] with κ hκ hκpos
  have hdecay : Tendsto (fun i => Real.exp (-(order κ (r i) : ℝ))) U (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp ((order_limit hκpos).comp hr)))
  have hlim : Tendsto (fun i => A * (K * K * Real.exp (-(order κ (r i) : ℝ)) * D)) U (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (((hdecay.const_mul (K * K)).mul_const D).const_mul A)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hκ] with i hi
  let F := displaced (step hν) (X.val i) (Y.val i) odd (order κ (r i)) (Energy.ticks (r i) s)
  have hnonneg : 0 ≤ K * K * Real.exp (-(order κ (r i) : ℝ)) :=
    mul_nonneg (mul_self_nonneg K) (Real.exp_pos _).le
  change ‖⟪u.val i, F (v.val i)⟫_ℂ‖ ≤ _
  calc
    _ ≤ ‖u.val i‖ * ‖F (v.val i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u.val i‖ * (‖F‖ * ‖v.val i‖) :=
      mul_le_mul_of_nonneg_left (F.le_opNorm _) (norm_nonneg _)
    _ ≤ _ := mul_le_mul (hA i) (mul_le_mul (hi odd) (hD i) (norm_nonneg _) hnonneg)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA0

set_option maxHeartbeats 900000 in
/-- The finite digit estimate gives the signed test for separated strip readings. -/
theorem strip_of_estimate {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop) (h : GapEstimate hν) : StripTest hν hW ht := by
  intro Q P hQ hP j σ δ hσ hδ hgap X Y hX hY
  obtain ⟨C, hC, hrows⟩ := rows_of_strip hQ hP hgap hX hY
  obtain ⟨A, hA⟩ := X.property
  obtain ⟨D, hD⟩ := Y.property
  let K := max (max A D) 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hXK (p : Index) : ‖X.val p‖ ≤ K :=
    (hA p).trans ((le_max_left A D).trans (le_max_left _ _))
  have hYK (p : Index) : ‖Y.val p‖ ≤ K :=
    (hD p).trans ((le_max_right A D).trans (le_max_left _ _))
  obtain ⟨s, hs, hest⟩ :=
    h (2 * C) K (2 * δ) j σ (mul_pos zero_lt_two hC) hK (mul_pos zero_lt_two hδ) hσ
  have hsep : ∀ᶠ i in U, ∃ B : Finset Sweep.Site, rowOn W X i B ∧ Edge.rowOutside W Y i B := by
    filter_upwards [hrows] with i hi
    obtain ⟨B, E, hx, hy, _, _, hg⟩ := hi
    have hdis : Disjoint E B := Finset.disjoint_left.mpr fun x hxE hxB => by
      have hx0 := hg x hxB x hxE
      rw [sub_self, mul_zero] at hx0
      exact (mul_pos hδ (Real.exp_pos (t i))).not_ge hx0
    refine ⟨B, hx, ?_⟩
    filter_upwards [hy] with q hq
    obtain ⟨hfit, M, hM⟩ := hq
    exact ⟨block q.2 E, block_disjoint q.2 hdis, hfit, M, hM⟩
  let r (i : ℕ) := Real.exp (t i) / 2
  have hr : Tendsto r U atTop := (Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two
  have hn : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ i in U, ∀ odd : Bool,
      ‖displaced (step hν) ((Edge.genuine ν W X).val i) ((Edge.genuine ν W Y).val i) odd
        (order κ (r i)) (Energy.ticks (r i) s)‖ ≤ K * K * Real.exp (-(order κ (r i) : ℝ)) := by
    filter_upwards [hest] with κ hκ
    filter_upwards [hrows, hr.eventually hκ] with i hi hiest
    obtain ⟨B, E, hx, hy, hB, hE, hg⟩ := hi
    intro odd
    rw [Edge.genuine_apply, Edge.genuine_apply]
    apply Edge.displaced_rows_bound hν hW hx hy hXK hYK odd
    have hb : 2 * C * r i = C * Real.exp (t i) := by dsimp only [r]; ring
    have hδ' : 2 * δ * r i = δ * Real.exp (t i) := by dsimp only [r]; ring
    intro T S hT hS
    exact hiest B E (by rw [hb]; exact hB) (by rw [hb]; exact hE)
      (by rw [hδ']; exact hg) T S hT hS odd
  exact ⟨s, hs, tested_of_whole hν hW ht hs hsep (vanishes_of_norm_bound hν hr hn)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
