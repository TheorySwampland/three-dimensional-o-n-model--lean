module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import Mathlib.Tactic.Linarith

/-! A one-sided estimate at each fixed secant is enough to make the
limiting angular deficit nonnegative. The mesh threshold is allowed
to depend on the secant and on the tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology ENNReal

open Critical NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ} {P : FieldLaw 2}

/-- Initial slope, including a possible infinite value at exceptional fields. -/
def slope (f : ℕ → FieldLaw 2 → ℝ) (P : FieldLaw 2) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (f n P)

/-- Use a positive real value on the exceptional set. Its time measure
vanishes on each orbit. The zero set is unchanged even pointwise. -/
def deficit (f : ℕ → FieldLaw 2 → ℝ) (P : FieldLaw 2) : ℝ :=
  if slope f P = ∞ then 1 else (slope f P).toReal

/-- Fixed-arm measurements on positive lattice spacings and on their
limiting fields. The continuum differences increase as the arm shrinks. -/
structure Secant (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (δ : FieldLaw 2 → ℝ) where
  lattice : ℕ → Spacing → ℝ
  field : ℕ → FieldLaw 2 → ℝ
  loss : ℕ → ℝ
  small : Tendsto loss atTop (𝓝 0)
  lower : ∀ n, ∀ ε > 0, ∀ᶠ a in atBot, -loss n - ε ≤ lattice n a
  limit : ∀ (a : ℕ → Spacing) (P : FieldLaw 2), Vanishing a →
    Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 P) →
      ∀ n, Tendsto (lattice n ∘ a) atTop (𝓝 (field n P))
  order : ∀ P ∈ clusterLaws ν S p, Monotone (fun n => field n P)
  value : ∀ P ∈ clusterLaws ν S p, δ P = deficit field P

namespace Secant

variable (H : Secant ν S p δ)

theorem bound (hP : P ∈ clusterLaws ν S p) (n : ℕ) : -H.loss n ≤ H.field n P := by
  obtain ⟨a, ha, hl⟩ := hP
  by_contra! hbad
  have he := half_pos (sub_pos.mpr hbad)
  have hv := ge_of_tendsto (H.limit a P ha hl n)
    ((Ratio.tendsto_atBot_of_vanishing ha).eventually (H.lower n _ he))
  linarith only [hv, hbad]

include H in
theorem nonneg (hP : P ∈ clusterLaws ν S p) : 0 ≤ δ P := by
  rw [H.value P hP, deficit]
  split
  · exact zero_le_one
  · exact ENNReal.toReal_nonneg

theorem pos_iff (hP : P ∈ clusterLaws ν S p) :
    0 < δ P ↔ 0 < slope H.field P := by
  rw [H.value P hP, deficit]
  split
  · rename_i hs
    rw [hs]
    exact iff_of_true zero_lt_one ENNReal.zero_lt_top
  · rename_i hs
    exact ENNReal.toReal_pos_iff.trans (and_iff_left (lt_top_iff_ne_top.mpr hs))

/-- The one-sided lattice loss makes the positive part immaterial
in the limit. At a finite endpoint the whole secant converges. -/
theorem tendsto_finite (hP : P ∈ clusterLaws ν S p) (hs : slope H.field P ≠ ∞) :
    Tendsto (fun n => H.field n P) atTop (𝓝 (δ P)) := by
  rw [H.value P hP, deficit, ite_eq_right hs]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    rcases lt_or_ge b 0 with hneg | hpos
    · have h := H.small.neg
      rw [neg_zero] at h
      exact (h.eventually_const_lt hneg).mono fun n hn => hn.trans_le (H.bound hP n)
    · obtain ⟨n, hn⟩ := lt_iSup_iff.mp ((ENNReal.ofReal_lt_iff_lt_toReal hpos hs).mpr hb)
      filter_upwards [eventually_ge_atTop n] with k hk
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpos).mp hn).trans_le (H.order _ hP hk)
  · intro b hb
    exact .of_forall fun n => ((ENNReal.ofReal_le_iff_le_toReal hs).mp
      (le_iSup (fun k => ENNReal.ofReal (H.field k P)) n)).trans_lt hb

theorem tendsto_infinite (hP : P ∈ clusterLaws ν S p) (hs : slope H.field P = ∞) :
    Tendsto (fun n => H.field n P) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hb := (ENNReal.ofReal_lt_top (r := b)).trans_eq hs.symm
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hb
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1.le.trans (H.order _ hP hk)

theorem continuous_field (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (n : ℕ) : ContinuousOn (H.field n) (clusterLaws ν S p) := by
  have h := Orbit.continuousOn_of_moving hν hS hp (F := fun _ => H.field n)
    (fun _ => H.lattice n) (fun ha hl _ => H.limit _ _ ha hl n)
  let r := Selection.Speed.spacing 0
  have hc : Continuous (fun μ : FieldLaw 2 => (r, μ)) := continuous_const.prodMk continuous_id
  have hm : MapsTo (fun μ => (r, μ)) (clusterLaws ν S p) (univ ×ˢ clusterLaws ν S p) :=
    fun _ hP => ⟨mem_univ _, hP⟩
  have ht := h.comp hc.continuousOn hm
  exact ht

theorem lowerSemicontinuousOn (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : LowerSemicontinuousOn (slope H.field) (clusterLaws ν S p) :=
  lowerSemicontinuousOn_iSup (f := fun n P => ENNReal.ofReal (H.field n P))
    fun n => (ENNReal.continuous_ofReal.comp_continuousOn
      (H.continuous_field hν hS hp n)).lowerSemicontinuousOn

include H in
theorem lower_orbit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p) (t : ℝ) (ht : 0 < δ (Orbit.timeAct p t P)) :
    ∀ᶠ u in 𝓝 t, 0 < δ (Orbit.timeAct p u P) := by
  have hm (u : ℝ) := Orbit.timeAct_mem hν hS hp hP u
  have hl : LowerSemicontinuous (fun s => slope H.field (Orbit.timeAct p s P)) :=
    lowerSemicontinuousOn_univ_iff.mp
      ((H.lowerSemicontinuousOn hν hS hp).comp (Orbit.continuous_timeAct hν hS hp hP).continuousOn
        (fun u _ => hm u))
  exact (hl t 0 ((H.pos_iff (hm t)).mp ht)).mono fun u hu => (H.pos_iff (hm u)).mpr hu

end Secant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
