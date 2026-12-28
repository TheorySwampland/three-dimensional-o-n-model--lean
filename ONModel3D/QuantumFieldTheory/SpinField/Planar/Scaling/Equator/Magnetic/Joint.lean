module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity

/-! Transfer the moving lattice limit to the cluster set. Both the law
and the physical positions vary. No common sequence realizing different
cluster laws needs to be chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Stress (position)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {a : ℕ → Spacing} {n : ℕ} {y : Config 2 n}

/-- The original lattice observable at the lower corner of each cell. -/
def sample (ν : State) (S : LatticeFamily) (p : RealTest) (l : Fin n → Fin 2)
    (b : Spacing) (x : Config 2 n) : ℝ :=
  (probeUnit ν S p b).val ^ n * spinMoment ν l (cell b ∘ x)

theorem rounded_limit (ha : Vanishing a) {Y : ℕ → Config 2 n} (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun j => position (a j) ∘ (cell (a j) ∘ Y j)) atTop (𝓝 y) := by
  refine tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hy i).congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) ha
  rw [dist_comm]
  exact rounded_dist (a j) (Y j i)

theorem sample_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (a k)) atTop (𝓝 μ))
    (l : Fin n → Fin 2) (hi : Function.Injective y) {Y : ℕ → Config 2 n}
    (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun j => sample ν S p l (a j) (Y j)) atTop (𝓝 (kernel μ n l y)) :=
  tendsto hν hS hp ha hl l hi (rounded_limit ha hy)

/-- The spatial modulus can be chosen independently of the particular cluster law. -/
theorem equicontinuous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (l : Fin n → Fin 2) (hi : Function.Injective y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ clusterLaws ν S p, ∀ x : Config 2 n, Function.Injective x →
      dist x y ≤ δ → dist (kernel μ n l x) (kernel μ n l y) ≤ ε := by
  obtain ⟨r, hr, hu⟩ := probe_uniform hν hS hp l hi hε
  refine ⟨r/2, half_pos hr, ?_⟩
  rintro μ ⟨a, ha, hl⟩ x hx hd
  refine le_of_tendsto ((sample_limit hν hS hp ha hl l hx tendsto_const_nhds).dist
    (sample_limit hν hS hp ha hl l hi tendsto_const_nhds)) ?_
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing ha).eventually hu,
    Tendsto.eventually_le_const (half_pos hr) ha] with j hj hs
  rw [Real.dist_eq]
  refine hj (cell (a j) ∘ x) (cell (a j) ∘ y) (fun i => ?_) fun i => ?_
  · exact (dist_triangle _ (x i) _).trans
      ((add_le_add ((rounded_dist _ _).trans hs) ((dist_le_pi_dist x y i).trans hd)).trans_eq
        (add_halves r))
  · exact (rounded_dist _ _).trans (hs.trans (half_le_self hr.le))

theorem continuousOn_kernel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (l : Fin n → Fin 2) (hi : Function.Injective y) :
    ContinuousOn (fun μ => kernel μ n l y) (clusterLaws ν S p) := by
  have hc := Orbit.continuousOn_of_moving hν hS hp (F := fun _ μ => kernel μ n l y)
    (fun _ b => sample ν S p l b y) (fun ha hl _ =>
      sample_limit hν hS hp ha hl l hi tendsto_const_nhds)
  let e : Spacing := ⟨1, zero_lt_one⟩
  have he : Continuous (fun μ : FieldLaw 2 => (e, μ)) := continuous_const.prodMk continuous_id
  exact hc.comp he.continuousOn fun _ hm => ⟨Set.mem_univ _, hm⟩

/-- Joint continuity includes the nonstationary points of the dilation orbit. -/
theorem continuousOn_joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (l : Fin n → Fin 2) :
    ContinuousOn (fun q : FieldLaw 2 × Config 2 n => kernel q.1 n l q.2)
      (clusterLaws ν S p ×ˢ {y | Function.Injective y}) := by
  rintro ⟨μ, y⟩ ⟨hm, hi⟩
  let D := clusterLaws ν S p ×ˢ {x : Config 2 n | Function.Injective x}
  have hfst : Tendsto Prod.fst (𝓝[D] (μ, y)) (𝓝[clusterLaws ν S p] μ) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt,
      mem_of_superset self_mem_nhdsWithin (fun _ hx => hx.1)⟩
  have hsnd : Tendsto Prod.snd (𝓝[D] (μ, y)) (𝓝 y) := continuous_snd.continuousWithinAt
  have ht := Tendsto.comp (continuousOn_kernel hν hS hp l hi μ hm) hfst
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := equicontinuous hν hS hp l hi (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp ht _ (half_pos hε),
    Metric.tendsto_nhds.mp hsnd _ hδ] with q hq h₁ h₂
  exact (dist_triangle _ (kernel q.1 n l y) _).trans_lt
    ((add_lt_add_of_le_of_lt (hu _ hq.1 _ hq.2 h₂.le) h₁).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic
end
