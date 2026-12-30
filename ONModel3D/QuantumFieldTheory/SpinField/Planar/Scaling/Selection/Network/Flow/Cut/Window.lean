module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A test can be chosen at a single reference law, then clipped at a common height throughout a neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {I P E W Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- A radial vector represented by a genuine bounded reading. -/
def Bounded {H : Type*} (test : (Ω → ℝ) → H → Prop) (L : ℝ) (y : H) : Prop :=
  ∃ Y : Ω → ℝ, test Y y ∧ ∀ ω, |Y ω| ≤ L

/-- The labels are approximated by windows at the reference law.
Only fixed pairings need to converge. The clipping bound is the
contraction from ordinary second moments to the radial space. -/
structure Window (l : Filter I) (u : ∀ i, P → H i) (u₀ : P → E)
    (μ : I → Measure Ω) (test : ∀ i, (Ω → ℝ) → H i → Prop)
    (X : I → W → Ω → ℝ) (v : ∀ i, W → H i) (v₀ : W → E) : Prop where
  dense : ∀ p, u₀ p ∈ closure (Set.range v₀)
  mixed : ∀ p w, Tendsto (fun i => ⟪u i p,v i w⟫_ℝ) l (𝓝 ⟪u₀ p,v₀ w⟫_ℝ)
  pair : ∀ w, Tendsto (fun i => ⟪v i w,v i w⟫_ℝ) l (𝓝 ⟪v₀ w,v₀ w⟫_ℝ)
  moment : ∀ w, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l,
    Integrable (fun ω => X i w ω ^ 4) (μ i) ∧ (∫ ω, X i w ω ^ 4 ∂μ i) ≤ K ∧
    ∀ L : ℝ, 0 < L → ∃ y, test i (fun ω => clip L (X i w ω)) y ∧
      ‖v i w-y‖^2 ≤ ∫ ω, (X i w ω-clip L (X i w ω))^2 ∂μ i

namespace Window

variable {l : Filter I} {u : ∀ i, P → H i} {u₀ : P → E}
    {μ : I → Measure Ω} {test : ∀ i, (Ω → ℝ) → H i → Prop}
    {X : I → W → Ω → ℝ} {v : ∀ i, W → H i} {v₀ : W → E}

theorem distance (h : Window l u u₀ μ test X v v₀) (p : P)
    (hp : Tendsto (fun i => ⟪u i p,u i p⟫_ℝ) l (𝓝 ⟪u₀ p,u₀ p⟫_ℝ)) (w : W) :
    Tendsto (fun i => ‖u i p-v i w‖) l (𝓝 ‖u₀ p-v₀ w‖) := by
  have ht : Tendsto (fun i => ‖u i p-v i w‖^2) l (𝓝 (‖u₀ p-v₀ w‖^2)) := by
    simp only [norm_sub_sq_real]
    simp only [← real_inner_self_eq_norm_sq]
    exact (hp.sub ((h.mixed p w).const_mul 2)).add (h.pair w)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

theorem approximate (h : Window l u u₀ μ test X v v₀) (p : P)
    (hp : Tendsto (fun i => ⟪u i p,u i p⟫_ℝ) l (𝓝 ⟪u₀ p,u₀ p⟫_ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in l, ∃ y, Bounded (test i) L y ∧ ‖u i p-y‖ ≤ ε := by
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp (h.dense p) (ε/2) (half_pos hε)
  rw [dist_eq_norm_sub] at hw
  obtain ⟨K,_,hk⟩ := h.moment w
  let L := (Real.sqrt K + 1)/(ε/2)
  have hL : 0 < L := by unfold L; positivity
  have h' : Real.sqrt K ≤ ε/2*L := by
    unfold L
    rw [mul_div_cancel₀ _ (half_pos hε).ne']
    exact le_of_lt (lt_add_one _)
  refine ⟨L,hL.le,?_⟩
  filter_upwards [hk,(h.distance p hp w).eventually (gt_mem_nhds hw)] with i hi hi'
  obtain ⟨y,hy,hd⟩ := hi.2.2 L hL
  have hb := le_of_sq_le_sq (hd.trans (clip_integral hi.1 hi.2.1 hL h')) (half_pos hε).le
  exact ⟨y,⟨_,hy,fun _ => abs_clip hL.le _⟩,(norm_sub_le_norm_sub_add_norm_sub _ (v i w) _).trans
    ((add_le_add hi'.le hb).trans_eq (add_halves _))⟩

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
