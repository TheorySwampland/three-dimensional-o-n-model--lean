module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Grid
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuation of a linear relation between vectors

If the inner products of a family of vectors are analytic near the
diagonal, membership in a closed subspace extends from an open set to a
connected set. The pair of a vector and a number is one vector of the
direct sum, so a reading of the vectors which agrees with an analytic
function on an open set agrees with it on the connected set.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Filter Metric Grid
open scoped Topology InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem extend_interior (v : X → H) {p : X}
    (hk : AnalyticAt ℝ (fun z : X × X => ⟪v z.1,v z.2⟫_ℝ) (p,p))
    (M : Submodule ℝ H) (hm : IsClosed (M : Set H))
    (hp : p ∈ closure (interior {x | v x ∈ M})) :
    p ∈ interior {x | v x ∈ M} := by
  obtain ⟨C,_,r,hr,hg⟩ := analytic_grid v hk
  obtain ⟨q,hq,hpq⟩ := Metric.mem_closure_iff.mp hp r hr
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  let x := q - p
  have hx : ‖x‖ ≤ r := by
    rw [show x = q - p from rfl, ← dist_eq_norm, dist_comm]
    exact hpq.le
  have hlim : Tendsto (fun n : ℕ => C * (1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C
  have hstep (m : ℕ) (y : X) (hy : ‖y‖ ≤ r) (hd : dist y x < 2 ^ m * δ) :
      v (p+y) ∈ M := by
    induction m generalizing y with
    | zero =>
      apply hnear
      rw [Metric.mem_ball, ← show p + x = q from add_sub_cancel p q, dist_add_left]
      simpa only [pow_zero, one_mul] using hd
    | succ m ih =>
      rw [pow_succ', mul_assoc] at hd
      change v (p+y) ∈ (M : Set H)
      rw [← hm.closure_eq]
      refine Metric.mem_closure_iff.mpr fun ε hε => ?_
      obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
        (hlim.eventually_lt_const hε)).exists
      obtain ⟨h,hxy,hball,hhalf⟩ := exists_grid hx hy hd n hn
      obtain ⟨w,hw,hb⟩ := hg M x h n hball
        (fun k hk => ih _ (hball k (by omega)) (hhalf k hk))
      rw [hxy] at hb
      exact ⟨w,hw,by rw [dist_eq_norm]; exact hb.trans_lt hn'⟩
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r,hr,?_⟩)
  intro y hy
  obtain ⟨m,hmy⟩ := pow_unbounded_of_one_lt (dist (y-p) x / δ) (by norm_num : (1:ℝ) < 2)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have ha := hstep m (y-p) hy.le ((div_lt_iff₀ hδ).mp hmy)
  rw [add_sub_cancel] at ha
  exact ha

/-- Local analyticity at each diagonal point suffices on a connected
set meeting the interior of the preimage of M. -/
theorem mem_of_analytic_diagonal {U : Set X} (hc : IsPreconnected U)
    (v : X → H) (hk : ∀ p ∈ U, AnalyticAt ℝ (fun z : X × X => ⟪v z.1,v z.2⟫_ℝ) (p,p))
    (M : Submodule ℝ H) (hm : IsClosed (M : Set H))
    (hn : (U ∩ interior {x | v x ∈ M}).Nonempty) : ∀ x ∈ U, v x ∈ M := by
  have hs : U ⊆ interior {x | v x ∈ M} :=
    hc.subset_of_closure_inter_subset isOpen_interior hn
      (fun _ hp => extend_interior v (hk _ hp.2) M hm hp.1)
  intro x hx
  have hmem := interior_subset (hs hx)
  exact hmem

/-- A reading agrees with an analytic function on the whole connected set. -/
theorem reading_on {U : Set X} (hc : IsPreconnected U) (v : X → H) (e : H)
    {h : X → ℝ} (hk : ∀ p ∈ U, AnalyticAt ℝ (fun z : X × X => ⟪v z.1, v z.2⟫_ℝ) (p, p))
    (hh : ∀ p ∈ U, AnalyticAt ℝ h p) (hn : ∃ p ∈ U, ∀ᶠ x in 𝓝 p, ⟪e, v x⟫_ℝ = h x) :
    ∀ x ∈ U, ⟪e, v x⟫_ℝ = h x := by
  let w (x : X) : WithLp 2 (H × ℝ) := WithLp.toLp 2 (v x, h x)
  let d : WithLp 2 (H × ℝ) := WithLp.toLp 2 (e, (-1 : ℝ))
  have hi (x : X) : w x ∈ (Submodule.span ℝ {d})ᗮ ↔ ⟪e, v x⟫_ℝ = h x := by
    have he : ⟪d, w x⟫_ℝ = ⟪e, v x⟫_ℝ - h x := by
      simp [w, d, WithLp.prod_inner_apply, sub_eq_add_neg]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, he, sub_eq_zero]
  obtain ⟨p, hp, hp'⟩ := hn
  intro x hx
  refine (hi x).mp (mem_of_analytic_diagonal hc w (fun p hp => ?_) _
    (Submodule.isClosed_orthogonal _) ⟨p, hp, mem_interior_iff_mem_nhds.mpr ?_⟩ x hx)
  · have h₁ : AnalyticAt ℝ (fun z : X × X => h z.1) (p, p) :=
      (hh p hp).comp (f := fun z : X × X => z.1) (x := (p, p)) analyticAt_fst
    have h₂ : AnalyticAt ℝ (fun z : X × X => h z.2) (p, p) :=
      (hh p hp).comp (f := fun z : X × X => z.2) (x := (p, p)) analyticAt_snd
    refine ((hk p hp).add (h₁.mul h₂)).congr (.of_forall fun z => ?_)
    simp [w, WithLp.prod_inner_apply, mul_comm]
  · filter_upwards [hp'] with y hy
    exact (hi y).mpr hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
