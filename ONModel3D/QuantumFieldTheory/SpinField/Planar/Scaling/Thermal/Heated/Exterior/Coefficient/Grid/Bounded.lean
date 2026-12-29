module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid.Domain
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dominated convergence of the clipped grid tables

The finite direction word is fixed while positions range over one
closed ball. The common almost everywhere limit can be read from
the first sequence without a measurability hypothesis on the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid

open Critical MeasureTheory QFTInfra.Foundation Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Dose.Forest
open scoped Topology
variable {M n k : ℕ} {X : Config 2 k} {u v : ℕ → ℕ}


def read (M : ℕ) (hu : ∀ i, 0 < u i) (A : ℕ → (Fin n → LatticeBond) → ℝ)
    (L : ℝ) (j : Fin n → Fin 3) (i : ℕ) (Y : Config 2 n) :=
  (↑(positions (Fin n) (M+1) (u i)) : Set _).indicator (cut L ∘ A i) (bonds hu i j Y)

theorem read_measurable (M : ℕ) (hu : ∀ i, 0 < u i) (A : ℕ → (Fin n → LatticeBond) → ℝ)
    (L : ℝ) (j : Fin n → Fin 3) (i : ℕ) : Measurable (read M hu A L j i) := by
  refine (measurable_of_countable _).comp (show Measurable (bonds hu i j) from ?_)
  exact Measurable.of_eval fun l =>
    ((Collision.measurable_cell _).comp (measurable_pi_apply l)).prodMk measurable_const

theorem read_bound (M : ℕ) (hu : ∀ i, 0 < u i) (A : ℕ → (Fin n → LatticeBond) → ℝ)
    {L : ℝ} (hl : 0 ≤ L) (j : Fin n → Fin 3) (i : ℕ) (Y : Config 2 n) :
    ‖read M hu A L j i Y‖ ≤ L := by
  rw [Real.norm_eq_abs,read,Set.indicator_apply]
  split
  · exact cut_bound hl _
  exact (abs_zero.trans_le hl)

theorem read_limit (hu : ∀ i, 0 < u i) (htu : Tendsto u atTop atTop)
    {A : ℕ → (Fin n → LatticeBond) → ℝ} {Y : Config 2 n} {c : ℝ}
    (hy : ∀ i, ‖Y i‖ ≠ (M:ℝ)+2) (j : Fin n → Fin 3)
    (h : Tendsto (fun i => A i (bonds hu i j Y)) atTop (𝓝 c)) (L : ℝ) :
    Tendsto (fun i => read M hu A L j i Y) atTop
      (𝓝 (if ∀ l, ‖Y l‖ ≤ (M:ℝ)+2 then cut L c else 0)) := by
  split_ifs with hY
  · have hd : Continuous (cut L) := continuous_const.min (continuous_const.max continuous_id)
    refine ((hd.tendsto c).comp h).congr' ?_
    filter_upwards [stable hu htu hy j] with i hi
    exact (Set.indicator_of_mem ((hi).mpr hY) (cut L ∘ A i)).symm
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [stable hu htu hy j] with i hi
  exact (Set.indicator_of_notMem (mt hi.mp hY) (cut L ∘ A i)).symm

variable {A B : ℕ → (Fin n → LatticeBond) → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (htu : Tendsto u atTop atTop) (htv : Tendsto v atTop atTop)
    (hs : ∀ Y : Config 2 n, Function.Injective Y → (∀ i l, Y i ≠ X l) →
      (∀ i, ‖Y i‖ ≠ (M:ℝ)+1) → (∀ i, ‖Y i‖ ≠ (M:ℝ)+2) →
      ∀ j : Fin n → Fin 3, ∃ c : ℝ,
        Tendsto (fun i => A i (bonds hu i j Y)) atTop (𝓝 c) ∧
        Tendsto (fun i => B i (bonds hv i j Y)) atTop (𝓝 c))

include htu htv hs

theorem bounded {L : ℝ} (hl : 0 ≤ L) :
    ∃ c : ℝ,
      Tendsto (fun i => mass (M+1) (u i) (cut L ∘ A i)) atTop (𝓝 c) ∧
      Tendsto (fun i => mass (M+1) (v i) (cut L ∘ B i)) atTop (𝓝 c) := by
  let S := Metric.closedBall (0 : Config 2 n) ((↑(M+1:ℕ) : ℝ)+2)
  let g (j : Fin n → Fin 3) (Y : Config 2 n) :=
    limUnder atTop (fun i => read M hu A L j i Y)
  have hg (j : Fin n → Fin 3) : ∀ᵐ Y ∂volume.restrict S,
      Tendsto (fun i => read M hu A L j i Y) atTop (𝓝 (g j Y)) ∧
      Tendsto (fun i => read M hv B L j i Y) atTop (𝓝 (g j Y)) := by
    filter_upwards [ae_restrict_of_ae (generic M X)] with Y hY
    obtain ⟨c,hc,hc'⟩ := hs Y hY.1 hY.2.1 hY.2.2.1 hY.2.2.2 j
    have ht := read_limit hu htu hY.2.2.2 j hc L
    unfold g
    rw [ht.limUnder_eq]
    exact ⟨ht,read_limit hv htv hY.2.2.2 j hc' L⟩
  have aux {w : ℕ → ℕ} (hw : ∀ i, 0 < w i) (F : ℕ → (Fin n → LatticeBond) → ℝ)
      (hf : ∀ j : Fin n → Fin 3, ∀ᵐ Y ∂volume.restrict S,
        Tendsto (fun i => read M hw F L j i Y) atTop (𝓝 (g j Y))) :
      Tendsto (fun i => mass (M+1) (w i) (cut L ∘ F i)) atTop
        (𝓝 (∑ j, ∫ Y in S, g j Y)) := by
    simp_rw [fun i => mass_eq (M+1) (hw i) (cut L ∘ F i)]
    refine tendsto_finsetSum _ fun j _ => ?_
    exact tendsto_integral_of_dominated_convergence (fun _ => L)
      (fun i => (read_measurable M hw F L j i).aestronglyMeasurable)
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
      (fun i => .of_forall (read_bound M hw F hl j i)) (hf j)
  exact ⟨_,aux hu A (fun j => (hg j).mono fun _ he => he.1),
    aux hv B (fun j => (hg j).mono fun _ he => he.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid
end
