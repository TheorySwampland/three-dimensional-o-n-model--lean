module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Average
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Convergence
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Result

/-! From the normalized synchronous square to the separated determinant.
First choose a fixed neighborhood on which a putative nonzero determinant
is separated from zero. Then let the lattice spacing tend to zero with
that neighborhood fixed. This permits constants depending on the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open Direction Filter
open scoped Topology

structure Limits (β : ℝ) (F : ℕ → Frame) (m l : Pair) (f h : Triple) : Prop where
  ordinary : PairLimit (fun i => (F i).m β) m
  remote : PairLimit (fun i => (F i).l β) l
  inserted : TripleLimit (fun i => (F i).f β) f
  mixed : TripleLimit (fun i => (F i).h β) h

/-- Each fixed small window admits a complete normalized synchronous
quadratic test with a finite upper bound uniform in the lattice index.
There is no requirement on individual summands or on shrinking windows. -/
def Localized (β : ℝ) (F : ℕ → Frame) (y x z : Point) : Prop :=
  ∀ U ∈ 𝓝 (x,z), ∃ (S : ℕ → Sample) (C : ℝ),
    ∀ᶠ i in atTop, (∀ j, (S i).p j ∈ U) ∧ (F i).quadratic β y (S i) ≤ C

variable {β : ℝ} {F : ℕ → Frame} {y x z : Point}
  {m l : Pair} {f h : Triple}

theorem Limits.cross (hl : Limits β F m l f h) (hxz : x ≠ z) (hyx : y ≠ x) (hyz : y ≠ z) :
    Tendsto (fun p : ℕ × Point × Point => (F p.1).cross β y p.2)
      (atTop ×ˢ 𝓝 (x,z)) (𝓝 (m x z * h y x z - l x z * f y x z)) :=
  ((hl.ordinary x z hxz).mul (hl.mixed.fixed y x z hxz hyx hyz)).sub
    ((hl.remote x z hxz).mul (hl.inserted.fixed y x z hxz hyx hyz))

theorem Frame.average_close (G : Frame) (S : Sample) {c ε : ℝ}
    (hs : ∀ j, dist (G.cross β y (S.p j)) c < ε) : dist (G.average β y S) c ≤ ε := by
  have he : ∑ j, S.w j * (G.cross β y (S.p j) - c) = G.average β y S - c := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S.mass, one_mul, average]
  rw [Real.dist_eq, ← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, S.w j * ε := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (S.nonneg j)]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using (hs j).le)
        (S.nonneg j)
    _ = ε := by rw [← Finset.sum_mul, S.mass, one_mul]

theorem Localized.zero (hw : Localized β F y x z) (hβ : 0 ≤ β) (hv : Vanishing β F y)
    {c : ℝ} (hc : Tendsto (fun p : ℕ × Point × Point => (F p.1).cross β y p.2)
      (atTop ×ˢ 𝓝 (x,z)) (𝓝 c)) : c = 0 := by
  by_contra hn
  have hp := half_pos (dist_pos.mpr hn)
  obtain ⟨a,ha,b,hb,he⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp hc _ hp)
  obtain ⟨S,C,hs⟩ := hw {p | b p} hb
  have ht := hv.average hβ (S := S) (hs.mono fun _ hi => hi.2)
  obtain ⟨i,hi,hS,ht'⟩ := (ha.and (hs.and (Metric.tendsto_nhds.mp ht _ hp))).exists
  have hu := (F i).average_close (S i) (β := β) (y := y) (c := c) (ε := dist c 0 / 2)
    (fun j => he hi (hS.1 j))
  rw [dist_comm] at hu
  exact lt_irrefl _ ((dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt hu ht').trans_eq (add_halves _)))

theorem identity (hβ : 0 ≤ β) (hl : Limits β F m l f h)
    (hv : ∀ y, Vanishing β F y)
    (hw : ∀ y x z, x ≠ z → y ≠ x → y ≠ z → Localized β F y x z)
    (y x z : Point) (hxz : x ≠ z) (hyx : y ≠ x) (hyz : y ≠ z) :
    m x z * h y x z = l x z * f y x z :=
  sub_eq_zero.mp ((hw y x z hxz hyx hyz).zero hβ (hv y) (hl.cross hxz hyx hyz))

theorem impossible (hβ : 0 ≤ β) (hl : Limits β F m l f h)
    (hv : ∀ y, Vanishing β F y)
    (hw : ∀ y x z, x ≠ z → y ≠ x → y ≠ z → Localized β F y x z)
    (ht : Transfer m l f h) (hu : Window l) : False :=
  Direction.impossible ht (identity hβ hl hv hw) hu

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end
