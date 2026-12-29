module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Row

/-! Widths tending to a fixed positive multiple of the realization
width. The multiple is chosen independently in each use of the
filter, after the wall constants have been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Gap.Screen
open scoped Topology

def level (u : ℕ → ℕ) : Filter ℕ where
  sets := {s | ∀ (n : ℕ → ℕ), (∀ j, 0 < n j) → Tendsto n atTop atTop →
    ∀ t : ℝ, 0 < t → Tendsto (fun j => (n j:ℝ)/u j) atTop (𝓝 t) → ∀ᶠ j in atTop, n j ∈ s}
  univ_sets := fun _ _ _ _ _ _ => .of_forall fun _ => trivial
  sets_of_superset := fun hx hxy n hn hg t ht hr => (hx n hn hg t ht hr).mono fun _ h => hxy h
  inter_sets := fun hx hy n hn hg t ht hr => (hx n hn hg t ht hr).and (hy n hn hg t ht hr)

variable {u n : ℕ → ℕ} {t : ℝ}

theorem level_le (u : ℕ → ℕ) : level u ≤ atTop :=
  fun _ h _ _ hg _ _ _ => hg.eventually h

theorem eventually_level {p : ℕ → Prop} :
    (∀ᶠ r in level u, p r) ↔ ∀ (n : ℕ → ℕ), (∀ j, 0 < n j) → Tendsto n atTop atTop →
      ∀ t : ℝ, 0 < t → Tendsto (fun j => (n j:ℝ)/u j) atTop (𝓝 t) → ∀ᶠ j in atTop, p (n j) :=
  Iff.rfl

theorem tendsto_level (hn : Tendsto n atTop atTop) (ht : 0 < t)
    (hr : Tendsto (fun j => (n j:ℝ) / u j) atTop (𝓝 t)) : Tendsto n atTop (level u) := by
  let m (j : ℕ) := max (n j) 1
  have he : n =ᶠ[atTop] m :=
    (hn.eventually_ge_atTop 1).mono fun _ h => (max_eq_left h).symm
  have hr' : Tendsto (fun j => (m j:ℝ)/u j) atTop (𝓝 t) :=
    hr.congr' (he.mono fun _ h => by rw [h])
  have hm : Tendsto m atTop (level u) :=
    fun _ h => h m (fun _ => zero_lt_one.trans_le (le_max_right ..)) (hn.congr' he) t ht hr'
  exact hm.congr' he.symm

theorem tends_level (hu : Tendsto u atTop atTop) : Tendsto u atTop (level u) := by
  refine tendsto_level hu one_pos (tendsto_const_nhds.congr' ?_)
  filter_upwards [hu.eventually_gt_atTop 0] with j hj
  exact (div_self (Nat.cast_pos.mpr hj : (0:ℝ) < u j).ne').symm

def Reflected (ν : ProbabilityMeasure (SpinConfiguration 2)) (u : ℕ → ℕ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ M : ℕ, 128 ≤ M → ∀ᶠ r : ℕ in level u,
    ∀ i : Fin 3, ∃ P : Poly r, P.Bound ν d C ∧ P.OddBoth ∧
      ∀ h : ℕ, 128*r ≤ h → h ≤ M*r →
        (h:ℝ)^12 * Shell.mirror ν (Flow.J r i - P.eval) h ≤ C * (r:ℝ)^12

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
end
