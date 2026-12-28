module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! A finite row can also be specified at separated lattice sites.
For each tolerance, one compactly supported preparation works for
all cluster laws simultaneously. On the site side only one realizing
sequence for each law needs to be tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Collision (State cell rounded_dist)
open Equator.Magnetic (sample kernel sample_limit probe_uniform close_window)
open Stress (position)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}

structure SiteWord where
  n : ℕ
  l : Fin n → Fin 2
  y : Config 2 n
  separated : Function.Injective y

namespace SiteWord

def eval (d : SiteWord) (μ : FieldLaw 2) : ℝ := kernel μ d.n d.l d.y

def grid (d : SiteWord) (ν : State) (S : LatticeFamily) (p : RealTest) (a : Spacing) : ℝ :=
  sample ν S p d.l a d.y

theorem sync (d : SiteWord) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) :
    Synchronized ν S p (d.grid ν S p) (fun Q => d.eval Q.val) :=
  fun _ _ ha ht => sample_limit hν hS hp ha ht d.l d.separated tendsto_const_nhds

theorem smooth (d : SiteWord) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Monomial, ∀ Q : ↥(clusterLaws ν S p), dist (d.eval Q.val) (v.eval Q.val) ≤ ε := by
  obtain ⟨r,hr,hu⟩ := probe_uniform hν hS hp d.l d.separated (half_pos he)
  obtain ⟨m,hm⟩ := (Rotation.radius_tendsto.eventually_le_const hr).exists
  let v : Monomial := ⟨d.n,d.l,Rotation.probes d.y m,
    fun i => (Rotation.probes_bump d.y m i).hasCompactSupport⟩
  refine ⟨v,fun Q => ?_⟩
  obtain ⟨a,ha,ht⟩ := Q.property
  have hl := probe_limit_of_tendsto hν hS hp ha ht
  have hb := close_window (ρ := fun _ => ν) hS ha hl d.l
    (fun i => (Rotation.probes_bump d.y m i).mono hm) he
    (fun k => d.grid ν S p (a k)) (by
      filter_upwards [(Ratio.tendsto_atBot_of_vanishing ha).eventually hu,
        ha.eventually_le_const hr] with k hk ha' u hu'
      exact hk u (cell (a k) ∘ d.y) hu' fun i => (rounded_dist _ _).trans ha')
  exact le_of_tendsto ((d.sync hν hS hp Q a ha ht).dist tendsto_const_nhds)
    (hb.mono fun _ hk => hk.le)

end SiteWord

structure SiteRow where
  count : ℕ
  weight : Fin count → ℝ
  word : Fin count → SiteWord

namespace SiteRow

def eval (d : SiteRow) (μ : FieldLaw 2) : ℝ :=
  ∑ i, d.weight i * (d.word i).eval μ

def grid (d : SiteRow) (ν : State) (S : LatticeFamily) (p : RealTest) (a : Spacing) : ℝ :=
  ∑ i, d.weight i * (d.word i).grid ν S p a

theorem sync (d : SiteRow) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) :
    Synchronized ν S p (d.grid ν S p) (fun Q => d.eval Q.val) := by
  intro Q a ha ht
  exact tendsto_finsetSum _ fun i _ => ((d.word i).sync hν hS hp Q a ha ht).const_mul _

theorem smooth (d : SiteRow) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Row, ∀ Q : ↥(clusterLaws ν S p), dist (d.eval Q.val) (v.eval Q.val) ≤ ε := by
  let B := ∑ i, |d.weight i|
  have hb : 0 < B + 1 := by unfold B; positivity
  have hd : 0 < ε / (B + 1) := by positivity
  choose w hw using fun i => (d.word i).smooth hν hS hp hd
  refine ⟨⟨d.count,d.weight,w⟩,fun Q => ?_⟩
  simp only [eval,Row.eval,Real.dist_eq,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |d.weight i| * (ε / (B + 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hw i Q) (abs_nonneg _)
    _ = B * (ε / (B + 1)) := (Finset.sum_mul _ _ _).symm
    _ ≤ ε := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
      (mul_div_cancel₀ _ hb.ne')

end SiteRow

variable {X : Type*} {Q : X → ↥(clusterLaws ν S p)} {g : X → ℝ}

/-- One row and one tolerance work for every parameter. For each
parameter we may use an independently chosen realizing sequence, and
the comparison need only hold infinitely often. -/
def Sampled (Q : X → ↥(clusterLaws ν S p)) (g : X → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ d : SiteRow, ∀ x : X, ∃ a : ℕ → Spacing, Vanishing a ∧
    Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 (Q x).val) ∧
    ∃ᶠ j in atTop, dist (d.grid ν S p (a j)) (g x) ≤ ε

theorem Sampled.of_row (d : SiteRow) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (he : ∀ x, d.eval (Q x).val = g x) : Sampled Q g := by
  refine fun ε hε => ⟨d,fun x => ?_⟩
  obtain ⟨a,ha,ht⟩ := (Q x).property
  refine ⟨a,ha,ht,?_⟩
  rw [← he x]
  exact ((Metric.tendsto_nhds.mp (d.sync hν hS hp (Q x) a ha ht) ε hε).mono
    fun _ he' => he'.le).frequently

theorem Sampled.measured (h : Sampled Q g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) : Measured Q g := by
  intro ε he
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨d,hd'⟩ := h _ hd
  obtain ⟨v,hv⟩ := d.smooth hν hS hp hd
  refine ⟨v,fun x b hb hl => ?_⟩
  obtain ⟨a,ha,ht,hx⟩ := hd' x
  have hg : dist (d.eval (Q x).val) (g x) ≤ ε / 4 :=
    le_of_tendsto_of_frequently ((d.sync hν hS hp (Q x) a ha ht).dist tendsto_const_nhds) hx
  filter_upwards [Metric.tendsto_nhds.mp (v.sync hν hS hp (Q x) b hb hl) _ hd] with j hj
  have h₁ := dist_triangle (v.grid ν (probeUnit ν S p) (b j)) (v.eval (Q x).val) (g x)
  have h₂ := dist_triangle (v.eval (Q x).val) (d.eval (Q x).val) (g x)
  rw [dist_comm (v.eval _) (d.eval _)] at h₂
  linarith [hv (Q x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
