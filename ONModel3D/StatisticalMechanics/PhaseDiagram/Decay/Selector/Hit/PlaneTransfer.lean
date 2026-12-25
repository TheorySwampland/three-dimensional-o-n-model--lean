module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.PlaneFinite
import Mathlib.Tactic

/-! The thermodynamic limit for the projection in a single colour plane,
plateau/hit.md (3). Both the root and the observed set may be translated before
the volume tends to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open Stiffness.Predict (coord)
open Far.Domination (pole inner_axis)
open scoped ComplexConjugate

def view (i j : Fin N) (δ c : ℝ) (w : Index N → ℝ) : ℝ :=
  planar δ (c * spin i j (fun a => w (.inl a))) (tensor i j fun a b => w (.inr (a,b)))

theorem continuous_view (hδ : 0 < δ) : Continuous (view i j δ c) := by
  have hM : Continuous fun w : Index N → ℝ => fun a : Fin N => w (.inl a) :=
    continuous_pi fun a => continuous_apply _
  have hG : Continuous fun w : Index N → ℝ => fun a b : Fin N => w (.inr (a,b)) :=
    continuous_pi fun a => continuous_pi fun b => continuous_apply _
  exact planar_continuous hδ (continuous_const.mul ((continuous_spin i j).comp hM))
    ((continuous_tensor i j).comp hG)

theorem weight_view (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hc : 0 < c) (hδ : 0 < δ)
    {k : ℕ} (hy : dyadicProjection k y ∉ B.image (dyadicProjection k))
    (hp : Set.InjOn (dyadicProjection k) (B : Set Site)) :
    weight h i j y B k ≤
      ∫ σ, view i j δ c (fun a : Index N => seen β (dyadicProjection k) B y (continuous_entry a)
        (lookOn B σ)) ∂(torusState N β (dyadicProjection k)).toMeasure := by
  let p := dyadicProjection k
  have hs : Continuous fun σ : SpinConfiguration N => fun a : Index N =>
      seen β p B y (continuous_entry a) (lookOn B σ) :=
    continuous_pi fun a => (seen β p B y (continuous_entry a)).continuous.comp (continuous_lookOn B)
  have ht : Continuous fun σ : SpinConfiguration N => view i j δ c (fun a : Index N =>
      seen β p B y (continuous_entry a) (lookOn B σ)) := (continuous_view hδ).comp hs
  rw [Far.Domination.integral_torus ht]
  refine (weight_le h hij _ _ _ hy).trans ((mean_plane Far.Domination.link_symm
    (Far.Domination.link_nonneg h.pos.le) hy hij hc hδ).trans_eq ?_)
  refine congrArg _ (funext fun η => ?_)
  unfold view
  dsimp only [p]
  refine congrArg₂ (planar δ) (congrArg (fun m => (c:ℂ) * spin i j m) (funext fun a => ?_))
    (congrArg (tensor i j) (funext fun a => funext fun b => ?_))
  · rw [seen_look _ hp, magnet]
    have he : coord (pole a) (dyadicProjection k y) = fun σ : DyadicTorus k → Spin N =>
        (σ (dyadicProjection k y)).val a := funext fun _ => inner_axis _ _
    rw [he]
    rfl
  · rw [seen_look _ hp, second]
    simp only [coord, inner_axis]
    rfl

theorem transfer_view (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hc : 0 < c) (hδ : 0 < δ)
    (hy : y ∉ B) {C : ℝ} (hC : ∀ M G, Response ν B y M G →
      ∫ σ, planar δ (c * spin i j (M σ)) (tensor i j (G σ)) ∂ν.toMeasure < C) :
    ∀ᶠ k in atTop, weight h i j y B k ≤ C := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose ns hns hw using hn
  have hns' : Tendsto ns atTop atTop := tendsto_atTop_mono hns tendsto_id
  obtain ⟨φ, g, hφ, hg, ht⟩ := exists_predictions h hy (f := entry (N := N))
    continuous_entry abs_entry hns'
  have hr : Response ν B y (fun σ a => g σ (.inl a)) (fun σ a b => g σ (.inr (a,b))) :=
    ⟨fun a => hg (.inl a), fun a b => hg (.inr (a,b))⟩
  have hl := ht (view i j δ c) (continuous_view hδ)
  have hf := hns'.comp hφ.tendsto_atTop
  obtain ⟨n, h1, h2, h3⟩ := ((hl.eventually (gt_mem_nhds (hC _ _ hr))).and
    ((hf.eventually (eventually_off hy)).and (hf.eventually (eventually_injOn_dyadic B)))).exists
  exact (hw (φ n)).not_ge ((weight_view h hij hc hδ h2 h3).trans h1.le)

/-- Transfer with the normalization of the double label. -/
theorem transfer_plane (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hc : 0 < c) (hδ : 0 < δ)
    (h0 : 0 ∉ B) {b C : ℝ} (hb : 0 < b) (hC : ∀ M G, Response ν B 0 M G →
      ∫ σ, planar δ (c * spin i j (M σ)) (tensor i j (G σ) / b) ∂ν.toMeasure < C)
    (y : Site) {S : Finset Site} (hS : ∀ s ∈ S, s - y ∈ B) :
    ∀ᶠ k in atTop, weight h i j y S k / b ≤ C := by
  have hy : y ∉ move y B := fun hy => h0 ((mem_move y _).mp (by simpa using hy))
  have hSB : S ⊆ move y B := fun s hs => by simpa using (mem_move y _).mpr (hS s hs)
  have he : ∀ M G, Response ν (move y B) y M G →
      ∫ σ, planar δ (c * spin i j (M σ)) (tensor i j (G σ)) ∂ν.toMeasure < C * b := by
    intro M G hm
    have hM : Continuous M := continuous_pi fun a => (hm.first a).continuous
    have hG : Continuous G := continuous_pi fun a => continuous_pi fun b => (hm.second a b).continuous
    have hV : Continuous fun σ => planar δ (c * spin i j (M σ)) (tensor i j (G σ)) :=
      planar_continuous hδ (continuous_const.mul ((continuous_spin i j).comp hM))
        ((continuous_tensor i j).comp hG)
    have ht := integral_translate (-y) ν hV
    rw [(translationInvariant_iff ν).mp h.stationary] at ht
    rw [ht, ← div_lt_iff₀ hb, ← integral_div]
    refine lt_of_eq_of_lt (integral_congr_ae (.of_forall fun σ => ?_)) (hC _ _ (hm.move_zero h.stationary))
    simp only [planar, div_mul_eq_mul_div, Complex.div_ofReal_re, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hb.le]
    ring
  filter_upwards [transfer_view h hij hc hδ hy he] with k hk
  exact (div_le_iff₀ hb).mpr ((weight_mono h hij hSB y k).trans hk)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
