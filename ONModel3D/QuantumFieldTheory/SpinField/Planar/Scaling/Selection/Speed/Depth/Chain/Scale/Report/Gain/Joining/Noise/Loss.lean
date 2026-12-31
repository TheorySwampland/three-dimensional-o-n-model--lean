module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sparse sum on the fine lattice is a zero-extended block sum.
The common dilation of the hidden field preserves its law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise

open Critical MeasureTheory Filter Reference
open UniqueCFT.Report (Law)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {h : ℝ} {n : ℕ}

open StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Recovery.Letter
open scoped Classical

variable {W : Reader (A × Tag.Bits)} {j : Fin 2} {f ψ : RealTest} {S : Finset Site}
    {w : Site → ℝ} {m : ℕ} {C K c p : ℝ}

variable {X : Field 2 → ℝ}

def loss (h : ℝ) (n : ℕ) (X : Field 2 → ℝ) (S : Finset Site) (w : Site → ℝ)
    (ω : Field 2) := ∑ i ∈ S, w i * X (Meet.Restart.shift i (D h n ω))

theorem loss_mem (hc : Stress.ConformalLaw μ h) (n : ℕ) (hX : MemLp X 2 μ.toMeasure)
    (S : Finset Site) (w : Site → ℝ) : MemLp (loss h n X S w) 2 μ.toMeasure := by
  refine memLp_finsetSum S (f := fun i ω => w i * X (Meet.Restart.shift i (D h n ω)))
    fun i _ => ?_
  exact (hX.comp_measurePreserving ((Meet.Restart.preserving hc i).comp
    (Letter.Packet.Sensor.preserving hc n))).const_mul _

theorem Window.loss_bound (a : Window S w m h K) (hK : 0 ≤ K) (hc : Stress.ConformalLaw μ h)
    (n : ℕ) (hp : p ≤ 1) (hC : 0 ≤ C) (hx : Measurable X) (hX : MemLp X 2 μ.toMeasure)
    (hr : ∀ i : Site, |∫ ω, X ω * X (Meet.Restart.shift i ω) ∂μ.toMeasure| ≤ C / (1+‖i‖)^(2*p)) :
    (∫ ω, loss h n X S w ω ^ 2 ∂μ.toMeasure) ≤ 26*K^2*C / ((width m:ℝ)^(p-h))^2 := by
  have hm : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  have hb := Real.rpow_pos_of_pos hm h
  let v := fun i => if i ∈ S then w i / (width m:ℝ)^h else 0
  have hv (i) (_ : i ∈ box m) : |v i| ≤ K / (width m:ℝ)^3 := by
    by_cases hi : i ∈ S
    · rw [show v i = w i / (width m:ℝ)^h from ite_eq_left hi,abs_div,abs_of_pos hb,div_le_iff₀ hb]
      exact a.small i hi
    rw [show v i = 0 from ite_eq_right hi,abs_zero]
    positivity
  have he : h+(p-h) = p := by ring
  have hh := Response.Block.shifted hc (he.trans_le hp) hC hx hX
    (fun i => by rw [he]; exact hr i) hv
  let g (ω : Field 2) := (∑ i ∈ box m, v i * ((width m:ℝ)^h * X (Meet.Restart.shift i ω)))^2
  have hg : Measurable g :=
    (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_const.mul
      (hx.comp (Meet.Restart.measurable_shift i)))).pow_const 2
  have hi := Letter.Packet.Sensor.preserving hc n
  have ha : (∫ ω, g (D h n ω) ∂μ.toMeasure) = ∫ ω, g ω ∂μ.toMeasure := by
    rw [← integral_map hi.measurable.aemeasurable hg.aestronglyMeasurable,hi.map_eq]
  refine le_trans (le_of_eq ?_) (ha.trans_le hh)
  refine integral_congr_ae (.of_forall fun ω => congrArg (· ^ 2) ?_)
  unfold loss
  refine Eq.trans ?_ (Finset.sum_subset a.sites (f := fun i =>
    v i * ((width m:ℝ)^h * X (Meet.Restart.shift i (D h n ω)))) (fun i _ hi => ?_))
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [show v i = w i / (width m:ℝ)^h from ite_eq_left hi,← mul_assoc,div_mul_cancel₀ _ hb.ne']
  rw [show v i = 0 from ite_eq_right hi,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise
