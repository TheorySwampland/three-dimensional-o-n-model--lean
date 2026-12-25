module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Pointwise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Reflected

/-! The trace bound in one half-integer plane, arrival/hilbert.md, last section. The
bound (4) is integrated over the seams of growing tori and the size of the torus is sent
to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open Finset Filter MeasureTheory
open Duration (Window)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {k : Fin 3} {up : Bool} {ω : ℕ → Measure Table} {p μ : Window} {d : ℕ → Window} {v : ℕ → ℝ}
  {Q : ℕ → ℕ → ℝ} {c : ℕ → ℕ → ℝ} {b n l D r : ℕ} {C ε lam R η : ℝ}

/-- The maximum over the translates in a box. -/
def top (r : ℕ) (W : Word) (A : Table) : ℝ := ⨆ x : box r, |read A (move x W)|

theorem box_inhabited (r : ℕ) : Nonempty (box r) := ⟨0, mem_box.mpr fun k => by simp⟩

theorem le_top {W : Word} {A : Table} {x : Site} (hx : x ∈ box r) :
    |read A (move x W)| ≤ top r W A :=
  le_ciSup (f := fun x : box r => |read A (move x W)|) (Set.finite_range _).bddAbove ⟨x, hx⟩

theorem top_sq_le (r : ℕ) (W : Word) (A : Table) :
    top r W A ^ 2 ≤ ∑ x ∈ box r, read A (move x W) ^ 2 := by
  have := box_inhabited r
  obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x : box r => |read A (move x W)|)
  rw [top, ← hx, sq_abs]
  exact single_le_sum (f := fun x => read A (move x W) ^ 2) (fun _ _ => sq_nonneg _) x.2

theorem integrable_top {m : Measure Table} {W : Word}
    (h : ∀ x ∈ box r, MemLp (fun A => read A (move x W)) 2 m) :
    Integrable (fun A => top r W A ^ 2) m := by
  refine (integrable_finsetSum _ fun x hx => (h x hx).integrable_sq).mono' ?_ (.of_forall fun A => ?_)
  · exact ((Measurable.iSup fun x : box r => (measurable_read _).abs).pow_const 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact top_sq_le r W A

theorem side_box {m : ℕ} (hm : 2 * m + 1 ≤ 2 * D) :
    (box m : Set Site) ⊆ side k up (2 * D - 1) := by
  intro x hx
  have := mem_box.mp (Finset.mem_coe.mp hx) k
  cases up <;> simp only [side] <;> simp <;> omega

theorem integral_split {m : Measure Table} {X Y Z : Table → ℝ} (hX : Integrable X m)
    (hY : Integrable Y m) (hZ : Integrable Z m) (a lam ε : ℝ) :
    ∫ A, (X A + a * Y A + (lam * X A + Z A / lam) / 2 / ε) ∂m =
      (∫ A, X A ∂m) + a * (∫ A, Y A ∂m) +
        (lam * (∫ A, X A ∂m) + (∫ A, Z A ∂m) / lam) / 2 / ε := by
  have h1 : Integrable (fun A => X A + a * Y A) m := hX.add (hY.const_mul a)
  have h2 : Integrable (fun A => lam * X A + Z A / lam) m := (hX.const_mul lam).add (hZ.div_const lam)
  have h3 : Integrable (fun A => (lam * X A + Z A / lam) / 2 / ε) m := (h2.div_const 2).div_const ε
  rw [integral_add h1 h3, integral_add hX (hY.const_mul a), integral_const_mul, integral_div,
    integral_div, integral_add (hX.const_mul lam) (hZ.div_const lam), integral_const_mul, integral_div]

/-- The sum of the reflected squares of the averaged words in one plane. -/
theorem direction (hs : Threshold.BoundaryState β ν) (hN : 2 ≤ N.val)
    (hω : IsSeam i j ν k up (2 * D - 1) ω) (hr : 1 ≤ r) (hD : 16 * r ≤ D) (hC : 0 ≤ C)
    (hbr : b ≤ r) (hp : IsSource p b) (hμ : IsSource μ r) (hh : ∀ x, μ x ≤ C / (D : ℝ) ^ 3)
    (hd : ∀ t < n, (d t).support ⊆ box b) (hε : 0 < ε) (hlam : 0 < lam)
    (hQ : ∀ a, 0 ≤ form n Q a)
    (hc : ∀ s < l, ∀ s' < l, (∑ t ∈ range n, ∑ u ∈ range n, c s t * c s' u * Q t u) +
      ε * ∑ t ∈ range n, c s t * c s' t = if s = s' then 1 else 0)
    (hT : ∀ t < n, ∀ᶠ L in atTop,
      ∫ A, top r (single p d v t * leg (flat D (4 * r))) A ^ 2 ∂ω L ≤ R)
    (hE : ∀ t < n, ∀ u < n, ∀ᶠ L in atTop,
      ∫ A, top r (mixed p d v Q t u * leg (flat D (4 * r))) A ^ 2 ∂ω L ≤ R) :
    let F := fun s => blur μ (centred p (∑ t ∈ range n, c s t • d t) (pair n (c s) v))
    ∑ s ∈ range l, D * reflected i j ν k (height up (2 * D - 1)) (F s) (F s) ≤
      3 * C ^ 2 * (376 + 4 / ε * (n * R) + (lam * 376 + n * (n * R) / lam) / 2 / ε) := by
  classical
  intro F
  set S : Set Site := side k up (2 * D - 1) with hSd
  have hbox {m : ℕ} (hm : m ≤ 6 * r) : (box m : Set Site) ⊆ S := side_box (by omega)
  have hin {w : Window} {m : ℕ} (hw : w.support ⊆ box m) (hm : m ≤ 6 * r) :
      (w.support : Set Site) ⊆ S := fun y hy => hbox hm (hw hy)
  have hds (s : ℕ) : (∑ t ∈ range n, c s t • d t).support ⊆ box b := by
    refine Finsupp.support_finsetSum.trans (biUnion_subset.mpr fun t ht => ?_)
    exact Finsupp.support_smul.trans (hd t (mem_range.mp ht))
  have hF (s : ℕ) : Graded S 1 (F s) := by
    refine Graded.sum _ fun x hx => Graded.scale ?_ _
    rw [move_centred]
    exact graded_centred (hin (slide_support hp.support (hμ.support hx)) (by omega))
      (hin (slide_support (hds s) (hμ.support hx)) (by omega))
  have hl : Graded S 1 (leg (flat D (2 * r))) := graded_leg (hin (flat_support _ _) (by omega))
  have hq (x) (hx : x ∈ box r) : ((slide x (flat D (4 * r))).support : Set Site) ⊆ S :=
    hin (slide_support (flat_support _ _) hx) (by omega)
  have hgT (t) (ht : t < n) (x) (hx : x ∈ box r) :
      Graded S 1 (move x (single p d v t * leg (flat D (4 * r)))) := by
    rw [move_single]
    exact graded_product (graded_single (hin (slide_support hp.support hx) (by omega))
      (hin (slide_support (hd t ht) hx) (by omega))) (hq x hx)
  have hgE (t) (ht : t < n) (u) (hu : u < n) (x) (hx : x ∈ box r) :
      Graded S 1 (move x (mixed p d v Q t u * leg (flat D (4 * r)))) := by
    rw [move_mixed]
    exact graded_product (graded_mixed (hin (slide_support hp.support hx) (by omega))
      (hin (slide_support (hd t ht) hx) (by omega))
      (hin (slide_support (hd u hu) hx) (by omega))) (hq x hx)
  have hlim : Tendsto (fun L => ∑ s ∈ range l, D * ∫ A, read A (F s) ^ 2 ∂ω L) atTop
      (𝓝 (∑ s ∈ range l, D * reflected i j ν k (height up (2 * D - 1)) (F s) (F s))) := by
    refine tendsto_finsetSum _ fun s _ => Tendsto.const_mul _ ?_
    simpa only [sq] using hω.glue _ _ (hF s) (hF s)
  refine le_of_tendsto hlim ?_
  have h1 : ∀ᶠ L in atTop, ∫ A, read A (leg (flat D (2 * r))) ^ 2 ∂ω L ≤ 376 := by
    have h2 := hω.glue _ _ hl hl
    have h3 := (flat_bound (i := i) (j := j) (k := k) (up := up) hs hN hr (by omega : 8 * r ≤ D)).trans_lt
      (by norm_num : (375:ℝ) < 376)
    simpa only [sq] using (h2.eventually (gt_mem_nhds h3)).mono fun _ h => h.le
  have h2 : ∀ᶠ L in atTop, ∀ s ∈ range l, MemLp (fun A => read A (F s)) 2 (ω L) :=
    (eventually_all_finset _).mpr fun s _ => hω.square _ (hF s)
  have h3 : ∀ᶠ L in atTop, ∀ t ∈ range n, ∀ x ∈ box r,
      MemLp (fun A => read A (move x (single p d v t * leg (flat D (4 * r))))) 2 (ω L) :=
    (eventually_all_finset _).mpr fun t ht => (eventually_all_finset _).mpr fun x hx =>
      hω.square _ (hgT t (mem_range.mp ht) x hx)
  have h4 : ∀ᶠ L in atTop, ∀ t ∈ range n, ∀ u ∈ range n, ∀ x ∈ box r,
      MemLp (fun A => read A (move x (mixed p d v Q t u * leg (flat D (4 * r))))) 2 (ω L) :=
    (eventually_all_finset _).mpr fun t ht => (eventually_all_finset _).mpr fun u hu =>
      (eventually_all_finset _).mpr fun x hx =>
        hω.square _ (hgE t (mem_range.mp ht) u (mem_range.mp hu) x hx)
  have h5 : ∀ᶠ L in atTop, ∀ t ∈ range n,
      ∫ A, top r (single p d v t * leg (flat D (4 * r))) A ^ 2 ∂ω L ≤ R :=
    (eventually_all_finset _).mpr fun t ht => hT t (mem_range.mp ht)
  have h6 : ∀ᶠ L in atTop, ∀ t ∈ range n, ∀ u ∈ range n,
      ∫ A, top r (mixed p d v Q t u * leg (flat D (4 * r))) A ^ 2 ∂ω L ≤ R :=
    (eventually_all_finset _).mpr fun t ht => (eventually_all_finset _).mpr fun u hu =>
      hE t (mem_range.mp ht) u (mem_range.mp hu)
  filter_upwards [hω.record (6 * r), h1, h2, h3, h4, h5, h6, hω.square _ hl]
    with L g0 g1 g2 g3 g4 g5 g6 g7
  have i1 : Integrable (fun A => read A (leg (flat D (2 * r))) ^ 2) (ω L) := g7.integrable_sq
  have i2 : Integrable (fun A => ∑ t ∈ range n,
      top r (single p d v t * leg (flat D (4 * r))) A ^ 2) (ω L) :=
    integrable_finsetSum _ fun t ht => integrable_top (g3 t ht)
  have i3 : Integrable (fun A => ∑ t ∈ range n, ∑ u ∈ range n,
      top r (mixed p d v Q t u * leg (flat D (4 * r))) A ^ 2) (ω L) :=
    integrable_finsetSum _ fun t ht => integrable_finsetSum _ fun u hu => integrable_top (g4 t ht u hu)
  have hm := integral_mono_ae (μ := ω L)
    (f := fun A => ∑ s ∈ range l, D * read A (F s) ^ 2)
    (g := fun A => 3 * C ^ 2 * (read A (leg (flat D (2 * r))) ^ 2 +
      4 / ε * ∑ t ∈ range n, top r (single p d v t * leg (flat D (4 * r))) A ^ 2 +
        (lam * read A (leg (flat D (2 * r))) ^ 2 + (∑ t ∈ range n, ∑ u ∈ range n,
          top r (mixed p d v Q t u * leg (flat D (4 * r))) A ^ 2) / lam) / 2 / ε))
    (integrable_finsetSum _ fun s hs => (g2 s hs).integrable_sq.const_mul _)
    (((i1.add (i2.const_mul _)).add
      ((((i1.const_mul _).add (i3.div_const _)).div_const _).div_const _)).const_mul _)
    (g0.mono fun A hA => pointwise hA (Set.subset_inter (hbox le_rfl) le_rfl) hC (by omega) hbr hp hμ
      hh hd hε hlam hQ hc (fun x hx t _ => le_top hx) (fun x hx t _ u _ => le_top hx))
  rw [integral_finsetSum _ fun s hs => (g2 s hs).integrable_sq.const_mul _] at hm
  simp only [integral_const_mul] at hm
  refine hm.trans ?_
  have e1 : ∫ A, (read A (leg (flat D (2 * r))) ^ 2 +
      4 / ε * ∑ t ∈ range n, top r (single p d v t * leg (flat D (4 * r))) A ^ 2 +
        (lam * read A (leg (flat D (2 * r))) ^ 2 + (∑ t ∈ range n, ∑ u ∈ range n,
          top r (mixed p d v Q t u * leg (flat D (4 * r))) A ^ 2) / lam) / 2 / ε) ∂ω L =
      (∫ A, read A (leg (flat D (2 * r))) ^ 2 ∂ω L) + 4 / ε * (∑ t ∈ range n,
        ∫ A, top r (single p d v t * leg (flat D (4 * r))) A ^ 2 ∂ω L) +
        (lam * (∫ A, read A (leg (flat D (2 * r))) ^ 2 ∂ω L) + (∑ t ∈ range n, ∑ u ∈ range n,
          ∫ A, top r (mixed p d v Q t u * leg (flat D (4 * r))) A ^ 2 ∂ω L) / lam) / 2 / ε := by
    rw [integral_split i1 i2 i3, integral_finsetSum _ fun t ht => integrable_top (g3 t ht),
      integral_finsetSum _ fun t ht => integrable_finsetSum _ fun u hu => integrable_top (g4 t ht u hu),
      sum_congr rfl fun t ht => integral_finsetSum _ fun u hu => integrable_top (g4 t ht u hu)]
  have e2 : ∑ t ∈ range n, ∫ A, top r (single p d v t * leg (flat D (4 * r))) A ^ 2 ∂ω L ≤ n * R := by
    simpa using sum_le_sum g5
  have e3 : ∑ t ∈ range n, ∑ u ∈ range n,
      ∫ A, top r (mixed p d v Q t u * leg (flat D (4 * r))) A ^ 2 ∂ω L ≤ n * (n * R) := by
    simpa using sum_le_sum fun t ht => sum_le_sum (g6 t ht)
  rw [e1]
  gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
