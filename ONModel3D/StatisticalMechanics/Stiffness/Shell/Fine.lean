module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Bond
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Bounded measurable functions of the configuration, and the balance of the energy
with a cutoff in the mean, continuity/scalar-variance/shell.md (16). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent)
open Walk (Walks pot push speed rate inflow inner)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β R : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Q S T : Finset Site} {g φ : Site → ℝ} {x : Site}

/-- A bounded measurable function. -/
structure Fine (f : SpinConfiguration N → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ B, ∀ σ, |f σ| ≤ B

namespace Fine

variable {f h : SpinConfiguration N → ℝ}

theorem integrable (hf : Fine f) : Integrable f ν.toMeasure := by
  obtain ⟨B, hB⟩ := hf.bound
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable B (.of_forall hB)

theorem mul (hf : Fine f) (hh : Fine h) : Fine fun σ => f σ * h σ := by
  obtain ⟨B, hB⟩ := hf.bound
  obtain ⟨C, hC⟩ := hh.bound
  refine ⟨hf.measurable.mul hh.measurable, B * C, fun σ => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB σ) (hC σ) (abs_nonneg _) ((abs_nonneg _).trans (hB σ))

theorem add (hf : Fine f) (hh : Fine h) : Fine fun σ => f σ + h σ := by
  obtain ⟨B, hB⟩ := hf.bound
  obtain ⟨C, hC⟩ := hh.bound
  exact ⟨hf.measurable.add hh.measurable, B + C, fun σ =>
    (abs_add_le _ _).trans (add_le_add (hB σ) (hC σ))⟩

theorem sub (hf : Fine f) (hh : Fine h) : Fine fun σ => f σ - h σ := by
  obtain ⟨B, hB⟩ := hf.bound
  obtain ⟨C, hC⟩ := hh.bound
  exact ⟨hf.measurable.sub hh.measurable, B + C, fun σ =>
    (abs_sub _ _).trans (add_le_add (hB σ) (hC σ))⟩

theorem const (c : ℝ) : Fine fun _ : SpinConfiguration N => c :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem sq (hf : Fine f) : Fine fun σ => f σ ^ 2 := by simpa only [pow_two] using hf.mul hf

theorem sum {ι : Type*} (I : Finset ι) {f : ι → SpinConfiguration N → ℝ} (h : ∀ i, Fine (f i)) :
    Fine fun σ => ∑ i ∈ I, f i σ := by
  choose B hB using fun i => (h i).bound
  exact ⟨Finset.measurable_fun_sum _ fun i _ => (h i).measurable, ∑ i ∈ I, B i, fun σ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hB i σ)⟩

end Fine

theorem fine_of_mem {f : SpinConfiguration N → ℝ} (hf : Measurable f) {B : ℝ}
    (h0 : ∀ σ, 0 ≤ f σ) (h : ∀ σ, f σ ≤ B) : Fine f :=
  ⟨hf, B, fun σ => (abs_of_nonneg (h0 σ)).trans_le (h σ)⟩

section

variable (hβ : 0 ≤ β) (hg : ∀ x, 0 ≤ g x)
include hβ

theorem fine_rate (E : Axes N) (x y : Site) : Fine (rate β E x y) :=
  fine_of_mem (measurable_rate hβ E x y) (fun σ => (rate_mem hβ E x y σ).1) fun σ =>
    (rate_mem hβ E x y σ).2

theorem fine_speed (E : Axes N) (x : Site) : Fine (speed β E x) :=
  fine_of_mem (Walk.measurable_speed hβ E x) (Walk.speed_nonneg hβ E x) fun σ =>
    Walk.speed_le_one β E x σ hβ

theorem fine_inflow (E : Axes N) (x : Site) : Fine (inflow β E x) :=
  fine_of_mem (Walk.measurable_inflow hβ E x) (Walk.inflow_nonneg hβ E x) (Walk.inflow_le hβ E x)

include hg in
theorem fine_pot (R : ℝ) (E : Axes N) (Q : Finset Site) (x : Site) : Fine (pot β R E Q g x) :=
  fine_of_mem (Walk.measurable_pot hβ R E Q g x) (Walk.pot_nonneg hβ hg R E x)
    (Walk.pot_le hβ hg R E x)

theorem fine_push (hg' : ∀ y ∈ Q, |g y| ≤ 1) (R : ℝ) (E : Axes N) (x : Site) :
    Fine (push β R E Q g x) :=
  fine_of_mem (Walk.measurable_push hβ R E Q g x) (Walk.push_nonneg β R E Q g x) fun σ =>
    (push_le β R E Q g x σ).trans (div_le_div_of_nonneg_right
      (abs_pull_le_card hβ le_rfl (Local.axisP E) hg' x σ) (sq_nonneg R))

include hg in
theorem fine_stir (R : ℝ) (E : Axes N) (Q : Finset Site) (φ : Site → ℝ) (e : LatticeBond) :
    Fine (stir β R E Q g φ e) :=
  (Fine.const _).mul (((fine_rate hβ E _ _).mul (fine_pot hβ hg R E Q _).sq).sub
    ((fine_rate hβ E _ _).mul (fine_pot hβ hg R E Q _).sq))

include hg in
theorem fine_kept (R : ℝ) (E : Axes N) (Q : Finset Site) (φ : Site → ℝ) (e : LatticeBond) :
    Fine (kept β R E Q g φ e) :=
  (((Fine.const _).mul (fine_rate hβ E _ _)).add ((Fine.const _).mul (fine_rate hβ E _ _))).mul
    ((fine_pot hβ hg R E Q _).sub (fine_pot hβ hg R E Q _)).sq

end

/-- shell.md (16). -/
theorem energy_cut (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x)
    (hg' : ∀ y ∈ Q, |g y| ≤ 1) (hT : ∀ x ∈ S, x ∈ T ∧ ∀ k : Fin 3, x - Pi.single k 1 ∈ T)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ : ∀ x ∉ S, φ x = 0) :
    ∑ e ∈ T ×ˢ (Finset.univ : Finset (Fin 3)), ∫ σ, kept β R E Q g φ e σ ∂ν.toMeasure ≤
      ∫ σ, ∑ e ∈ T ×ˢ (Finset.univ : Finset (Fin 3)), stir β R E Q g φ e σ ∂ν.toMeasure +
        2 * ∑ x ∈ S, φ x * ∫ σ, speed β E x σ * push β R E Q g x σ * pot β R E Q g x σ
          ∂ν.toMeasure := by
  have hu := fine_pot hβ.le hg R E Q
  have f1 (x : Site) : Fine fun σ => inflow β E x σ * pot β R E Q g x σ ^ 2 :=
    (fine_inflow hβ.le E x).mul (hu x).sq
  have f2 (x : Site) : Fine (spent β R E Q g x) := Fine.sum _ fun y =>
    (fine_rate hβ.le E x y).mul ((hu x).sub (hu y)).sq
  have f4 (x : Site) : Fine fun σ => speed β E x σ * push β R E Q g x σ * pot β R E Q g x σ :=
    ((fine_speed hβ.le E x).mul (fine_push hβ.le hg' R E x)).mul (hu x)
  have f3 (x : Site) : Fine (paid β R E Q g x) :=
    (Fine.sum _ fun y => (fine_rate hβ.le E x y).mul (hu y).sq).add ((Fine.const 2).mul (f4 x))
  have h1 : ∫ σ, ∑ x ∈ S, φ x * (inflow β E x σ * pot β R E Q g x σ ^ 2 + spent β R E Q g x σ -
      paid β R E Q g x σ) ∂ν.toMeasure ≤ 0 := by
    rw [integral_finsetSum _ fun x _ => ((Fine.const _).mul (((f1 x).add (f2 x)).sub
      (f3 x))).integrable]
    refine Finset.sum_nonpos fun x _ => ?_
    rw [integral_const_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (hφ0 x) ?_
    rw [integral_sub ((f1 x).add (f2 x)).integrable (f3 x).integrable,
      integral_add (f1 x).integrable (f2 x).integrable]
    linarith [integral_site h hβ hi hR hg hg' x]
  simp only [sum_balance hT hφ, Finset.sum_sub_distrib] at h1
  have g1 := Fine.sum (T ×ˢ (Finset.univ : Finset (Fin 3))) fun e => fine_kept hβ.le hg R E Q φ e
  have g2 := Fine.sum (T ×ˢ (Finset.univ : Finset (Fin 3))) fun e => fine_stir hβ.le hg R E Q φ e
  have g3 := Fine.sum S fun x => (Fine.const (φ x)).mul (f4 x)
  rw [integral_sub (g1.sub g2).integrable ((Fine.const 2).mul g3).integrable,
    integral_sub g1.integrable g2.integrable, integral_const_mul,
    integral_finsetSum _ fun e _ => (fine_kept hβ.le hg R E Q φ e).integrable,
    integral_finsetSum _ fun x _ => ((Fine.const (φ x)).mul (f4 x)).integrable] at h1
  simp only [integral_const_mul] at h1
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
