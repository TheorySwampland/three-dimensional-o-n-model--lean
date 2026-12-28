module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Realization
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Physical pulse tables on a single heated orbit. The signed
comparison at fixed positive arm length passes to the limit only
after the temperature has been fixed throughout the lattice row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Set (Ici Icc)
open Equator.Window (Secant arm lossRate summable_lossRate)
open Equator.Window.Pulse (Tables OrderedArm profile_bound exponent exponent_pos)

def secant (q : FieldLaw 2 → ℝ → ℝ) (Z : FieldLaw 2 → ℝ) (k : ℕ) (Y : FieldLaw 2) : ℝ :=
  q Y (arm k) - Z Y

/-- The motion tables are only tested on the physical orbit, not on
any moving family of arbitrarily late scales in the individual rows. -/
structure Physical (P : FieldLaw 2) (G : ℝ → ℝ) (q : FieldLaw 2 → ℝ → ℝ)
    (Z : FieldLaw 2 → ℝ) (B K H E : ℝ) : Prop where
  bound : 0 ≤ B
  cost : 0 ≤ K
  step : 0 < H
  width : 0 < E
  strip : ∀ s, Z (flow P G s) ≤ B
  order : ∀ s, OrderedArm (q (flow P G s))
  words : ∀ s, Tables (q (flow P G s)) (Z (flow P G s)) K H E
  time : ∀ k, Continuous (fun s => secant q Z k (flow P G s))
  shift : ∀ (s : ℕ → ℝ) (Q : FieldLaw 2), Tendsto (fun i => |s i|) atTop atTop →
    HasFieldLimit atTop (flow P G ∘ s) Q → ∀ k,
    TendstoLocallyUniformly (fun i t => secant q Z k (flow P G (s i + t)))
      (fun t => secant q Z k (flow Q (profile Q) t)) atTop

variable {P : FieldLaw 2} {G : ℝ → ℝ} {q : FieldLaw 2 → ℝ → ℝ}
  {Z : FieldLaw 2 → ℝ} {B K H E η : ℝ}

theorem Physical.observation (h : Physical P G q Z B K H E) (ho : Orbit P G η) :
    Observation P G (secant q Z) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  refine ⟨fun t j k hjk => sub_le_sub ?_ le_rfl, h.time, ?_⟩
  · exact (h.order t).secant (Real.exp_pos _) (Real.exp_pos _)
      (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hjk)))
  · intro s Q hs hl k
    have he : flow Q (profile Q) 0 = Q :=
      tendsto_nhds_unique (ho.shift hl 0).1 (hl.1.congr fun i => by simp)
    have hu := h.shift s Q hs hl k
    refine ⟨hu.continuous (Eventually.of_forall
      fun i => (h.time k).comp (continuous_const.add continuous_id)).frequently, ?_⟩
    simpa only [add_zero, he] using
      hu.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ (0 : ℝ))

/-- The late angular tables use a summable loss before any selection
of the row index. This is the fixed-field pulse bound on both
logarithmic ends of the orbit. -/
theorem Physical.lower (h : Physical P G q Z B K H E) :
    ∃ e : ℕ → ℝ, Summable e ∧ (∀ k, 0 < e k) ∧
      ∀ k s, -e k ≤ secant q Z k (flow P G s) := by
  obtain ⟨A, hA, ha⟩ := profile_bound h.bound
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) h.cost) h.step h.width
  refine ⟨lossRate A exponent, summable_lossRate _ exponent_pos,
    fun _ => mul_pos hA (Real.exp_pos _), fun k s => ?_⟩
  have ho := h.order s
  have hb := ha (q (flow P G s)) (Z (flow P G s))
    ⟨ho.nonneg, h.strip s, (h.words s).words ho h.cost⟩ (arm k) (Real.exp_pos _)
  have he : arm k ^ exponent = Real.exp (-exponent * k) := by
    rw [arm, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  rw [he] at hb
  unfold lossRate secant
  linarith only [hb]

variable {F : ℕ → ℝ × ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {z c C R : ℝ}
  {t : ℕ → ℝ} {u : ℕ → ℕ → ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → ℝ}

theorem Identifies.of_uniform {f : ℕ → FieldLaw 2 → ℝ}
    (hl : ∀ᶠ k in atTop, TendstoLocallyUniformly (fun i s => u i k (t i + s))
      (fun s => f k (flow P G s)) atTop) : Identifies P G f u t := by
  filter_upwards [hl] with k hk a b ε hε
  have h := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_Icc (a := a) (b := b))).mp hk.tendstoLocallyUniformlyOn
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with i hi s hs
  have hdist := hi s hs
  rw [Real.dist_eq] at hdist
  linarith only [(abs_lt.mp hdist).2]

theorem Physical.angular (h : Physical P G q Z B K H E) (ho : Orbit P G η)
    (hx : Measurable x) (hR : ∀ᵐ w ∂ρ, |x w| ≤ R ∧ |y w| ≤ R)
    (hf : ∀ᶠ i in atTop, Secant (F i) (g i) z c C)
    (hc : 0 < c) (hb : FixedAperture (reading F z t))
    (ha : Average ρ x y u g t) (hi : Identifies P G (secant q Z) u t) :
    Angular P G (deficit (secant q Z)) := by
  obtain ⟨e, he, hp, hl⟩ := h.lower
  exact (h.observation ho).angular_of_average hx hR hf hc hb ha hi he hp hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
