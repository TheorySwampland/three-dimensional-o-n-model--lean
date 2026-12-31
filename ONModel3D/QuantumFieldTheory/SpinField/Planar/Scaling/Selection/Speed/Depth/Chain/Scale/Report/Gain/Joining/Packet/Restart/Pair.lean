module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Approx
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from a common finite approximation to the stationary pairing for a varying finite table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology BoundedContinuousFunction

namespace Restart

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}


open Recovery.Letter (Word)
open Letter.Packet.Sensor (Approaches step)

variable {I : Type*} {l : Filter I} {ν : I → FieldLaw 2} {d : I → ℝ}
    {V : I → Reader A}

theorem probe_limit (h : Approx l ν d K U V)
    (hc : ∀ᶠ i in l, ConformalLaw (ν i) (d i))
    (hw : Approaches μ (fun n => (step Δ K)^[n] U) W)
    (hμ : ConformalLaw μ Δ) (hu : Meet.Restart.Regular U)
    (hν : Tendsto ν l (𝓝 μ)) (hd : Tendsto d l (𝓝 Δ))
    (x : Word A n) (H : Field 2 →ᵇ ℝ) :
    Tendsto (fun i => probe (ν i) (V i) x H) l (𝓝 (probe μ W x H)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let C := ‖H‖ * (box n).card
  have hC : 0 ≤ C := by unfold C; positivity
  let η := (ε/3)/(C+1)
  have hη : 0 < η := by unfold η; positivity
  have hp {r : ℝ} (hr : r ≤ η) : C*r ≤ ε/3 :=
    (mul_le_mul_of_nonneg_left hr hC).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
        (mul_div_cancel₀ _ (by positivity : C+1 ≠ 0)))
  obtain ⟨j,hj,hj'⟩ := ((h η hη).and (center hw hη)).exists
  have ht := finite hν hd (iterates hu K (j+1)) x H
  filter_upwards [hj,hc,Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with i hi hi' hit
  have h₁ := (probe_diff hi' (V i) (chain (d i) K U j) x H).trans (hp hi)
  have h₂ := (probe_diff hμ W (chain Δ K U j) x H).trans (hp hj')
  rw [dist_comm] at h₂
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt h₁
    ((dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le hit h₂))).trans_eq (by ring))

theorem expansion (μ : FieldLaw 2) (W : Reader A) (f : Word A n → ℝ) (H : Field 2 →ᵇ ℝ) :
    (∫ ω, mean W n f ω * H ω ∂μ.toMeasure) = ∑ x, f x * probe μ W x H := by
  simp only [mean,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun x _ => (probe_integrable μ W x H).const_mul (f x))]
  exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _

theorem pair (h : Approx l ν d K U V)
    (hc : ∀ᶠ i in l, ConformalLaw (ν i) (d i))
    (hw : Approaches μ (fun n => (step Δ K)^[n] U) W)
    (hμ : ConformalLaw μ Δ) (hu : Meet.Restart.Regular U)
    (hν : Tendsto ν l (𝓝 μ)) (hd : Tendsto d l (𝓝 Δ))
    {g : I → Word A n → ℝ} {f : Word A n → ℝ}
    (hf : Tendsto g l (𝓝 f)) (H : Field 2 →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, mean (V i) n (g i) ω * H ω ∂(ν i).toMeasure) l
      (𝓝 (∫ ω, mean W n f ω * H ω ∂μ.toMeasure)) := by
  simp only [expansion]
  exact tendsto_finsetSum _ fun x _ => (tendsto_pi_nhds.mp hf x).mul
    (probe_limit h hc hw hμ hu hν hd x H)

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
