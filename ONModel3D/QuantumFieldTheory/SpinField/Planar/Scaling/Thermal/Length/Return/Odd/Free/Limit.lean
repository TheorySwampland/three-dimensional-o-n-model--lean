module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Limit

/-! The physical words, their signed probes and their first
insertions converge from the finite active graph. Every fixed
finite dose occurs entirely inside the exhaustion eventually. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Free
open Collision Collision.Replica Collision.Replica.Free

open Filter NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : State} (hν : Active ν)
variable {Λ : Finset Site} {p n : Legs} {v w : Dose}

theorem finite_physical (hv : v.support ⊆ Λ) (hp : Inside Λ p) (hn : Inside Λ n) :
    physical (XY.freeLaw (temperature hν) Λ) v p n =
      Replica.physical (graphOf hν Λ) (field Λ v) (trim Λ p) (trim Λ n) := by
  have h := finite_mean hν Λ ((continuous_word continuous_spin (trim Λ p) (trim Λ n)).mul
    (Replica.continuous_tilt (field Λ v)))
  simp only [Pi.mul_apply, word_spin_restrict, cast_trim hp, cast_trim hn, tilt_restrict hv] at h
  exact h

theorem finite_observed (hv : v.support ⊆ Λ) (hp : Inside Λ p) (hn : Inside Λ n) :
    observed (XY.freeLaw (temperature hν) Λ) v p n =
      Replica.observed (graphOf hν Λ) (field Λ v) (trim Λ p) (trim Λ n) := by
  have h := finite_mean hν Λ ((continuous_word continuous_folded (trim Λ p) (trim Λ n)).mul
    (Replica.continuous_tilt (field Λ v)))
  simp only [Pi.mul_apply, word_folded_restrict, cast_trim hp, cast_trim hn, tilt_restrict hv] at h
  exact h

variable (v : Dose)

include hν in
theorem tendsto_physical (p n : Legs) :
    Tendsto (fun Λ => Replica.physical (graphOf hν Λ) (field Λ v) (trim Λ p) (trim Λ n))
      atTop (𝓝 (physical ν v p n)) := by
  refine (tendsto_mean hν ((continuous_word continuous_spin p n).mul (continuous_tilt v))).congr' ?_
  filter_upwards [eventually_ge_atTop v.support, inside_eventually p, inside_eventually n]
    with Λ hv hp hn
  exact finite_physical hν hv hp hn

include hν in
theorem tendsto_observed (p n : Legs) :
    Tendsto (fun Λ => Replica.observed (graphOf hν Λ) (field Λ v) (trim Λ p) (trim Λ n))
      atTop (𝓝 (observed ν v p n)) := by
  refine (tendsto_mean hν ((continuous_word continuous_folded p n).mul (continuous_tilt v))).congr' ?_
  filter_upwards [eventually_ge_atTop v.support, inside_eventually p, inside_eventually n]
    with Λ hv hp hn
  exact finite_observed hν hv hp hn

include hν in
theorem tendsto_mass :
    Tendsto (fun Λ => Replica.mass (graphOf hν Λ) (field Λ v)) atTop (𝓝 (mass ν v)) :=
  tendsto_physical hν v [] []

theorem linear_support (hw : w.support ⊆ Λ) (p n : Legs) :
    Chain.linear (graphOf hν Λ) (field Λ v) (field Λ w) (trim Λ p) (trim Λ n) =
      Replica.physical (graphOf hν Λ) (field Λ v) (trim Λ p) (trim Λ n) +
        ∑ i ∈ w.support, w i * ∑ l : Bool, Replica.physical (graphOf hν Λ) (field Λ v)
          (trim Λ ((l,i)::p)) (trim Λ ((!l,i)::n)) := by
  rw [Chain.linear, ← sum_field hw (fun i => ∑ l : Bool, Replica.physical (graphOf hν Λ)
    (field Λ v) (trim Λ ((l,i)::p)) (trim Λ ((!l,i)::n)))]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [trim_cons i.property]

include hν in
theorem tendsto_linear (w : Dose) (p n : Legs) :
    Tendsto (fun Λ => Chain.linear (graphOf hν Λ) (field Λ v) (field Λ w) (trim Λ p) (trim Λ n))
      atTop (𝓝 (Collision.Replica.Free.linear ν v w p n)) := by
  have hi (i : Site) := (tendsto_finsetSum Finset.univ (fun l _ =>
    tendsto_physical hν v ((l,i)::p) ((!l,i)::n))).const_mul (w i)
  refine ((tendsto_physical hν v p n).add
    (tendsto_finsetSum w.support (fun i _ => hi i))).congr' ?_
  filter_upwards [eventually_ge_atTop w.support] with Λ hw
  exact (linear_support hν v hw p n).symm

end Free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
