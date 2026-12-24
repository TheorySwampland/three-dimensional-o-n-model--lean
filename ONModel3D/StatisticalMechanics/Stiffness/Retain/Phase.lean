module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Empty
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Signal
import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Projection
import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Result
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Product
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Rare
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Low heights in an ordered phase. On an axis with a positive mean, separated
boxes rarely all contain a low site, and the height at one site has a power
tail at zero, road.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open MeasureTheory
open Color
open Mark (Axes)
open Frozen (IsSelectedState IsSignal)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Scalar (cells Separated)
open scoped Classical InnerProductSpace ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {u : Spin N}

/-- The amplitudes on an axis with a positive mean are a signal at zero field. -/
theorem phase_signal (hβ : 0 < β) (hν : IsPhase β ν) (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ) :
    ∃ C : ℝ, 0 < C ∧ IsSignal ν.toMeasure (amplitude u.val) β 0 ⟪u.val, magnetization ν⟫_ℝ C := by
  have h0 : magnetization ν ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hu
    exact lt_irrefl _ hu
  have hn : ‖magnetization ν‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  let e : Spin N := ⟨‖magnetization ν‖⁻¹ • magnetization ν, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
  have he : magnetization ν = spontaneousMagnetization N β • e.val := by
    rw [← hν.length]
    exact (smul_inv_smul₀ hn _).symm
  obtain ⟨C, hC, h⟩ := Frozen.exists_signal N hβ
  have hs := IsPhase.selected hν he
  have h1 := h ν e u 0 hs (hs.axis_pos hu).le
  rw [zero_mul] at h1
  exact ⟨C, hC, h1⟩

/-- The event of a low site in every box of a family. -/
def lowBoxes (β : ℝ) (v : SpinSpace N) (r : ℕ) (S : Finset Site) (t : ℝ) :
    Set (SpinConfiguration N) :=
  {η | ∀ z ∈ S, ∃ x ∈ move z (box r), height β 0 (amplitude v η) x < t}

theorem measurable_lowBoxes (hβ : 0 ≤ β) (u : Spin N) (r : ℕ) (S : Finset Site) (t : ℝ) :
    MeasurableSet (lowBoxes β u.val r S t) := by
  have he : lowBoxes β u.val r S t =
      ⋂ z ∈ S, ⋃ x ∈ move z (box r), {η | height β 0 (amplitude u.val η) x < t} := by
    ext η
    simp [lowBoxes]
  rw [he]
  exact Finset.measurableSet_biInter _ fun z _ => Finset.measurableSet_biUnion _ fun x _ =>
    measurableSet_lt (measurable_height hβ 0 u x) measurable_const

/-- The law of the environment gives the event the probability in the phase. -/
theorem shade_real {A : Set (SpinConfiguration N)} (hA : MeasurableSet A)
    (h : ∀ σ, cover E σ ∈ A ↔ σ ∈ A) : (shade E ν).toMeasure.real A = ν.toMeasure.real A := by
  rw [shade, ProbabilityMeasure.toMeasure_map, measureReal_def, measureReal_def,
    Measure.map_apply (continuous_cover E).measurable hA]
  congr 2
  ext σ
  exact h σ

/-- road.md (6) on an axis whose amplitudes are read from the environment. -/
theorem exists_phase_rare (hβ : 0 < β) (hν : IsPhase β ν) (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ)
    (hc : ∀ σ, amplitude u.val (cover E σ) = amplitude u.val σ) (K : ℝ) :
    ∃ (r₀ : ℕ) (M c : ℝ), 1 ≤ r₀ ∧ 0 < M ∧ 0 < c ∧ ∀ r ≥ r₀, ∀ S : Finset Site, Separated r S →
      (∀ x ∈ cells r S, ∑ y ∈ cells r S, (1 + dist x y)⁻¹ ≤ K * (r:ℝ) ^ 2) →
        (shade E ν).toMeasure.real (lowBoxes β u.val r S (Real.exp (-(M * r)))) ≤
          3 * Real.exp (-(c * S.card * r)) := by
  obtain ⟨C, hC, hs⟩ := phase_signal hβ hν hu
  obtain ⟨B, hB, hp⟩ := exists_product N hβ.le
  obtain ⟨r₀, M, c, hr₀, hM, hc0, h⟩ := exists_rare hβ
    ⟨hu, Frozen.inner_magnetization_le ν u⟩ hC hB K
  refine ⟨r₀, M, c, hr₀, hM, hc0, fun r hr S hS he => ?_⟩
  rw [shade_real (measurable_lowBoxes hβ.le u r S _) fun σ => by
    simp only [lowBoxes, Set.mem_ofPred_eq, hc]]
  exact h ν.toMeasure (amplitude u.val) hs (fun I q hq => hp ν hν.gibbs u I q hq) r hr S hS he

theorem phase_isRare (hβ : 0 < β) (hν : IsPhase β ν) (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ)
    (hc : ∀ σ, amplitude u.val (cover E σ) = amplitude u.val σ) : IsRare β E ν u.val := by
  intro K
  obtain ⟨r₀, M, c, _, _, hc0, h⟩ := exists_phase_rare hβ hν hu hc K
  exact ⟨r₀, M, 3, c, hc0, h⟩

/-- The height at one site is rarely small. -/
theorem phase_power (hβ : 0 < β) (hν : IsPhase β ν) (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ)
    (hc : ∀ σ, amplitude u.val (cover E σ) = amplitude u.val σ) : HasPowerTail β E ν u.val := by
  obtain ⟨r₀, M, c, hr₀, hM, hc0, h⟩ := exists_phase_rare hβ hν hu hc Scalar.spreadEnergy
  obtain ⟨C, b, hb, hb1, hp⟩ := exists_power hM hc0 r₀
  refine ⟨C, b, hb, hb1, fun x t ht => ?_⟩
  refine hp (fun t => (shade E ν).toMeasure.real {η | height β 0 (amplitude u.val η) x < t})
    (fun s t hst => measureReal_mono (fun η (hη : _ < s) => hη.trans_le hst)) (fun t =>
      measureReal_le_one) (fun r hr => ?_) t ht
  have hr1 : 1 ≤ r := hr₀.trans hr
  have hl := Scalar.SpreadAt.leaf (p := x) (c := x) hr1 (by simp)
  have h1 := h r hr {x} hl.separated fun y hy => hl.subfamily subset_rfl hy
  rw [Finset.card_singleton, Nat.cast_one, mul_one] at h1
  refine (measureReal_mono fun η hη => ?_).trans h1
  intro z hz
  rw [Finset.mem_singleton.mp hz]
  exact ⟨x, Scalar.mem_cell_iff.mpr (by simp), hη⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
