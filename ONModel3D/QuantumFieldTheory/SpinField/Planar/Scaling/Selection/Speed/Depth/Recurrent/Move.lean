module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

/-! Fixed integer translations of the logarithmic mesh preserve the
visit filter of a scaling law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Critical Critical.Interaction Filter MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ ℓ : ℝ}

theorem fixed_move (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hΔ : Scales Q Δ) (hℓ : 0 < ℓ) (s₀ : ℝ) (j : ℤ) :
    Tendsto (move j) (visit ν S p Q s₀ ℓ) (visit ν S p Q s₀ ℓ) := by
  cases j with
  | negSucc k =>
    have hm : move (Int.negSucc k) = fun n => n - (k+1) := by
      funext n
      unfold move
      omega
    rw [hm]
    exact fixed_back hν hS hp hQ hΔ hℓ s₀ (k+1)
  | ofNat k =>
    have hm : move (Int.ofNat k) = fun n => n + k := by
      funext n
      change ((n : ℤ) + (k : ℤ)).toNat = n + k
      omega
    rw [hm]
    have := probe_visit_countablyGenerated hν hS hp (vanishing_mesh s₀ hℓ) Q
    apply tendsto_of_seq_tendsto
    intro n hn
    obtain ⟨hn', hnQ⟩ := tendsto_inf.mp hn
    have ht : Tendsto (fun i => time s₀ ℓ (n i)) atTop atTop := (tendsto_time s₀ hℓ).comp hn'
    have hY := tendsto_comap_iff.mp hnQ
    have he := Equator.Orbit.tendsto_timeAct hν hS hp ht hY
      (tendsto_const_nhds (x := ℓ * (k : ℝ)))
    rw [show Equator.Orbit.timeAct p (ℓ * (k : ℝ)) Q = Q from
      Equator.Orbit.act_eq_of_scales hν hS hp hQ hΔ _] at he
    refine tendsto_inf.mpr ⟨(tendsto_add_atTop_nat k).comp hn', tendsto_comap_iff.mpr ?_⟩
    have htime (i : ℕ) : time s₀ ℓ i + ℓ * (k : ℝ) = time s₀ ℓ (i+k) := by
      simp only [time, Nat.cast_add, mul_add, add_assoc]
    simpa only [mesh, Function.comp_def, htime] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
