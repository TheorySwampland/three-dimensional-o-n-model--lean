module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Direction

/-! The readings of arrival/hilbert.md for one state: the forms of the page, the size of
the constants, and the smallness of the two maxima from the two pages quoted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open Finset Filter MeasureTheory
open Duration (Window window two)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p μ : Window} {d : ℕ → Window} {b n D r : ℕ} {K : ℝ} {k : Fin 3} {up : Bool}

theorem defect_combination (p : Window) (n : ℕ) (a a' : ℕ → ℝ) (d : ℕ → Window) :
    defect i j ν p (∑ t ∈ range n, a t • d t) (∑ t ∈ range n, a' t • d t) =
      ∑ t ∈ range n, ∑ u ∈ range n, a t * a' u * defect i j ν p (d t) (d u) := by
  simp only [← defectForm_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring

theorem two_combination (p : Window) (n : ℕ) (a : ℕ → ℝ) (d : ℕ → Window) :
    two i j ν p (∑ t ∈ range n, a t • d t) = pair n a fun t => two i j ν p (d t) := by
  simp only [← twoMap_apply, map_sum, map_smul, smul_eq_mul, pair]

theorem two_sq_le (h : Threshold.BoundaryState β ν) (hp : 0 ≤ p) {e : Window}
    (he : two i j ν p (e.mapRange (fun a => |a|) abs_zero) ≤ K) : two i j ν p e ^ 2 ≤ K ^ 2 := by
  have h0 (x : Site) : 0 ≤ charge i j 1 ν x := by
    rw [Growth.charge_one h.stationary h.isotropic]
    exact mul_nonneg (by positivity) (h.point x).1
  have h1 : |two i j ν p e| ≤ two i j ν p (e.mapRange (fun a => |a|) abs_zero) := by
    rw [two_sum h.stationary, two_sum h.stationary]
    have h2 : (e.mapRange (fun a : ℝ => |a|) abs_zero).support = e.support := by
      ext x
      simp
    rw [h2]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
    rw [abs_mul, abs_mul, abs_of_nonneg (hp x), abs_of_nonneg (h0 _), Finsupp.mapRange_apply]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans he) 2

theorem echo_word (p e : Window) (h : ℤ) :
    echo ν (word i j ν p e) (.axis k) h =
      reflected i j ν k h (centred p e (two i j ν p e)) (centred p e (two i j ν p e)) := by
  rw [echo, reflected]
  simp only [observe_centred]

theorem echo_spread (μ p e : Window) (h : ℤ) :
    echo ν (spread μ (word i j ν p e)) (.axis k) h =
      reflected i j ν k h (blur μ (centred p e (two i j ν p e)))
        (blur μ (centred p e (two i j ν p e))) := by
  have hb (σ : SpinConfiguration N) : spread μ (word i j ν p e) σ =
      observe i j σ (blur μ (centred p e (two i j ν p e))) := by
    rw [blur, map_sum, spread, Finsupp.sum]
    exact sum_congr rfl fun x _ => by rw [map_mul, observe_C, observe_move, observe_centred]
  rw [echo, reflected]
  simp only [hb]

theorem side_near {m : ℕ} (hm : 2 * m ≤ D) : (box m : Set Site) ⊆ side k up D := by
  intro x hx
  have := mem_box.mp (Finset.mem_coe.mp hx) k
  cases up <;> simp only [side] <;> simp <;> omega

/-- The two smallness statements for all indices, from the step (2) of the page. -/
theorem small (hr : IsReflectionPositiveState ν.toMeasure) (h : Threshold.BoundaryState β ν)
    {q : Window} {G : ℝ} (hp : IsSource p b) (hq : q.support ⊆ box (D / 4)) (hb : 4 * b ≤ D)
    (hd : ∀ t < n, IsWindow i j ν p b K (d t))
    (hG : ∀ e : ℕ → Window, (∀ t < 2, IsWindow i j ν p b K (e t)) →
      let H := single p e (fun t => two i j ν p (e t)) 0 * leg q
      let J := double p e (fun t => two i j ν p (e t)) (fun t u => defect i j ν p (e t) (e u)) 0 1 *
        leg q
      reflected i j ν k (height up D) H H ≤ G ∧ reflected i j ν k (height up D) J J ≤ G) :
    let v := fun t => two i j ν p (d t)
    let Q := fun t u => defect i j ν p (d t) (d u)
    (∀ t < n, reflected i j ν k (height up D) (single p d v t * leg q) (single p d v t * leg q) ≤ G) ∧
      ∀ t < n, ∀ u < n, reflected i j ν k (height up D) (mixed p d v Q t u * leg q)
        (mixed p d v Q t u * leg q) ≤ 3 * (1 + 2 * K ^ 2) * G := by
  intro v Q
  have key (t u : ℕ) (ht : t < n) (hu : u < n) :
      reflected i j ν k (height up D) (single p d v t * leg q) (single p d v t * leg q) ≤ G ∧
      reflected i j ν k (height up D) (double p d v Q t u * leg q) (double p d v Q t u * leg q) ≤ G := by
    have h1 := hG (fun l => if l = 0 then d t else d u) (fun l _ => by
      split_ifs
      exacts [hd t ht, hd u hu])
    exact h1
  refine ⟨fun t ht => (key t t ht ht).1, fun t ht u hu => ?_⟩
  have hS : (box (D / 4) : Set Site) ⊆ side k up D := side_near (by omega)
  have hbox {w : Window} (hw : w.support ⊆ box b) : (w.support : Set Site) ⊆ (box (D / 4) : Set Site) :=
    fun y hy => box_mono (by omega) (hw hy)
  have hqs : (q.support : Set Site) ⊆ (box (D / 4) : Set Site) := fun y hy => hq hy
  have g1 := graded_product (graded_double (u := v) (Q := Q) (hbox hp.support)
    (hbox (hd t ht).support) (hbox (hd u hu).support)) hqs
  have g2 (l) (hl : l < n) := graded_product (graded_single (u := v) (hbox hp.support)
    (hbox (hd l hl).support)) hqs
  have h1 : mixed p d v Q t u * leg q = double p d v Q t u * leg q -
      MvPolynomial.C (v t) * (single p d v u * leg q) -
        MvPolynomial.C (v u) * (single p d v t * leg q) := by
    rw [mixed]
    ring
  rw [h1]
  refine (reflected_three hr (box (D / 4)).finite_toSet hS g1 ((g2 u hu).scale (v t))
    ((g2 t ht).scale (v u))).trans ?_
  rw [reflected_scale, reflected_scale]
  have h2 := (key t u ht hu).2
  have h3 (l l') (hl : l < n) (hl' : l' < n) : v l ^ 2 * reflected i j ν k (height up D)
      (single p d v l' * leg q) (single p d v l' * leg q) ≤ K ^ 2 * G :=
    mul_le_mul (two_sq_le h hp.nonneg (hd l hl).response) (key l' l' hl' hl').1
      (reflected_nonneg hr (box (D / 4)).finite_toSet hS (g2 l' hl')) (sq_nonneg K)
  have h4 := h3 t u ht hu
  have h5 := h3 u t hu ht
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
