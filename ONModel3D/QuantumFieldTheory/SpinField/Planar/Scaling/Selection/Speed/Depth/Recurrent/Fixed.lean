module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Scaling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scaling law is visited on every fixed logarithmic mesh. Moving
back a fixed number of steps preserves convergence along its visit filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ ℓ : ℝ}

theorem fixed_recurrent (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hΔ : Scales Q Δ) (hℓ : 0 < ℓ) (s₀ : ℝ) :
    (visit ν S p Q s₀ ℓ).NeBot := by
  obtain ⟨a, ha, haQ⟩ := hQ
  let t (j : ℕ) := -Real.log (a j).val
  have ht : Tendsto t atTop atTop := tendsto_neg_log ha
  have hY : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 Q) := by
    simpa only [t, spacing_neg_log] using haQ
  obtain ⟨b, hb, hnear⟩ := exists_preceding s₀ hℓ ht
  have hweak : Tendsto (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (b j))) atTop (𝓝 Q) := by
    apply tendsto_def.mpr
    intro V hV
    have hw := Equator.Orbit.fixed_window hν hS hp ht hY hΔ
      (mem_inf_of_right (preimage_mem_comap hV)) ℓ zero_lt_one
    filter_upwards [hnear, hw] with j hj hwj
    have hd : |time s₀ ℓ (b j) - t j| ≤ ℓ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hj.1)]
      linarith only [hj.2]
    have hv := (hwj _ hd).1
    rw [show t j + (time s₀ ℓ (b j) - t j) = time s₀ ℓ (b j) by ring] at hv
    exact hv
  have hv : Tendsto b atTop (visit ν S p Q s₀ ℓ) :=
    tendsto_inf.mpr ⟨hb, tendsto_comap_iff.mpr hweak⟩
  exact hv.neBot

theorem fixed_back (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hΔ : Scales Q Δ) (hℓ : 0 < ℓ) (s₀ : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => n - k) (visit ν S p Q s₀ ℓ) (visit ν S p Q s₀ ℓ) := by
  have := probe_visit_countablyGenerated hν hS hp (vanishing_mesh s₀ hℓ) Q
  apply tendsto_of_seq_tendsto
  intro n hn
  obtain ⟨hn', hnQ⟩ := tendsto_inf.mp hn
  have ht : Tendsto (fun j => time s₀ ℓ (n j)) atTop atTop := (tendsto_time s₀ hℓ).comp hn'
  have hY := tendsto_comap_iff.mp hnQ
  have he := Equator.Orbit.tendsto_timeAct hν hS hp ht hY
    (tendsto_const_nhds (x := -(ℓ * (k : ℝ))))
  rw [show Equator.Orbit.timeAct p (-(ℓ * (k : ℝ))) Q = Q from
    Equator.Orbit.act_eq_of_scales hν hS hp hQ hΔ _] at he
  refine tendsto_inf.mpr ⟨(tendsto_sub_atTop_nat k).comp hn', tendsto_comap_iff.mpr ?_⟩
  refine he.congr' ?_
  filter_upwards [hn'.eventually_ge_atTop k] with j hj
  have htime : time s₀ ℓ (n j) + -(ℓ * (k : ℝ)) = time s₀ ℓ (n j - k) := by
    unfold time
    rw [Nat.cast_sub hj]
    ring
  simp only [mesh, Function.comp_apply, htime]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
