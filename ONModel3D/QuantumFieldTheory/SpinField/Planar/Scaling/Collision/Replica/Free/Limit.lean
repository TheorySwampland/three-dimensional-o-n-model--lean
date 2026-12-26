module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.External

/-! Pass from finite graphs to the two independent free copies by
volume exhaustion. The first-order response is a sum over a fixed
finite support, even though the graph itself grows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open Filter NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {Λ : Finset Site} {p n : Legs} {v w : Dose}

theorem finite_physical (hv : v.support ⊆ Λ) (hp : Inside Λ p) (hn : Inside Λ n) :
    physical (XY.freeLaw betaChi Λ) v p n =
      Replica.physical (graph Λ) (field Λ v) (trim Λ p) (trim Λ n) := by
  have h := finite_mean Λ ((continuous_word continuous_spin (trim Λ p) (trim Λ n)).mul
    (Replica.continuous_tilt (field Λ v)))
  simp only [Pi.mul_apply, word_spin_restrict, cast_trim hp, cast_trim hn, tilt_restrict hv] at h
  exact h

theorem finite_observed (hv : v.support ⊆ Λ) (hp : Inside Λ p) (hn : Inside Λ n) :
    observed (XY.freeLaw betaChi Λ) v p n =
      Replica.observed (graph Λ) (field Λ v) (trim Λ p) (trim Λ n) := by
  have h := finite_mean Λ ((continuous_word continuous_folded (trim Λ p) (trim Λ n)).mul
    (Replica.continuous_tilt (field Λ v)))
  simp only [Pi.mul_apply, word_folded_restrict, cast_trim hp, cast_trim hn, tilt_restrict hv] at h
  exact h

variable {ν : State} (hν : IsFreeBoundaryState betaChi ν) (v : Dose)

include hν in
theorem tendsto_physical (p n : Legs) :
    Tendsto (fun Λ => Replica.physical (graph Λ) (field Λ v) (trim Λ p) (trim Λ n))
      atTop (𝓝 (physical ν v p n)) := by
  refine (tendsto_mean hν ((continuous_word continuous_spin p n).mul (continuous_tilt v))).congr' ?_
  filter_upwards [eventually_ge_atTop v.support, inside_eventually p, inside_eventually n]
    with Λ hv hp hn
  exact finite_physical hv hp hn

include hν in
theorem tendsto_observed (p n : Legs) :
    Tendsto (fun Λ => Replica.observed (graph Λ) (field Λ v) (trim Λ p) (trim Λ n))
      atTop (𝓝 (observed ν v p n)) := by
  refine (tendsto_mean hν ((continuous_word continuous_folded p n).mul (continuous_tilt v))).congr' ?_
  filter_upwards [eventually_ge_atTop v.support, inside_eventually p, inside_eventually n]
    with Λ hv hp hn
  exact finite_observed hv hp hn

include hν in
theorem tendsto_mass :
    Tendsto (fun Λ => Replica.mass (graph Λ) (field Λ v)) atTop (𝓝 (mass ν v)) :=
  tendsto_physical hν v [] []

theorem linear_support (hw : w.support ⊆ Λ) (p n : Legs) :
    Chain.linear (graph Λ) (field Λ v) (field Λ w) (trim Λ p) (trim Λ n) =
      Replica.physical (graph Λ) (field Λ v) (trim Λ p) (trim Λ n) +
        ∑ i ∈ w.support, w i * ∑ l : Bool, Replica.physical (graph Λ) (field Λ v)
          (trim Λ ((l,i)::p)) (trim Λ ((!l,i)::n)) := by
  rw [Chain.linear, ← sum_field hw (fun i => ∑ l : Bool, Replica.physical (graph Λ)
    (field Λ v) (trim Λ ((l,i)::p)) (trim Λ ((!l,i)::n)))]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [trim_cons i.property]

include hν in
theorem tendsto_linear (w : Dose) (p n : Legs) :
    Tendsto (fun Λ => Chain.linear (graph Λ) (field Λ v) (field Λ w) (trim Λ p) (trim Λ n))
      atTop (𝓝 (linear ν v w p n)) := by
  have hi (i : Site) := (tendsto_finsetSum Finset.univ (fun l _ =>
    tendsto_physical hν v ((l,i)::p) ((!l,i)::n))).const_mul (w i)
  refine ((tendsto_physical hν v p n).add
    (tendsto_finsetSum w.support (fun i _ => hi i))).congr' ?_
  filter_upwards [eventually_ge_atTop w.support] with Λ hw
  exact (linear_support v hw p n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
