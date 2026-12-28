module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Comparison

/-! Appending independent noise leaves the conditional spin laws
and the averaged local errors unchanged, also for words obtained
by restriction at the edge of a finite report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {A B : Type} [Fintype A] [Fintype B] {c : Site} {L n : ℕ}
    (P : Sensor A c L) (b : Law B)

def pair (T : Sensor B c L) : Sensor (A × B) c L where
  read σ i := (P.read σ i).pair (T.read σ i)
  measurable i x := (P.measurable i x.1).mul (T.measurable i x.2)
  support i x _ _ h := congrArg₂ (· * ·) (P.support i x.1 h) (T.support i x.2 h)

def noise (c : Site) (L : ℕ) : Sensor B c L where
  read _ _ := b
  measurable _ _ := measurable_const
  support _ _ _ _ _ := rfl

theorem localError_noise (v : Site) (y : Word (A × B) n) :
    (P.pair (noise b c L)).localError v y = P.localError v (fun i => (y i).1) := by
  refine Channel.mark_eq c L v _ _ 0 0
    (Finset.prod_pos (s := rows n v) (fun i _ => b.positive (y i).2)) ?_
  intro σ
  rw [likelihood_part,likelihood_part]
  simp only [pair,noise,Law.pair,Finset.prod_mul_distrib]
  exact mul_comm _ _

variable [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]

theorem average_noise (n : ℕ) (v : Site) :
    (P.pair (noise b c L)).average n v = P.average n v := by
  funext σ
  let e : Word (A × B) n ≃ Word A n × Word B n :=
    Equiv.arrowProdEquivProdArrow ↥(box n) (fun _ => A) (fun _ => B)
  let U := Law.array (fun _ : ↥(box n) => b)
  unfold average
  rw [integral_draw,integral_draw,← e.symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h (y : Word B n) :
      (P.pair (noise b c L)).weight (e.symm (x,y)) σ =
        P.weight x σ * U.mass y := by
    simp only [weight,array,Law.array,pair,Law.pair,noise,Finset.prod_mul_distrib]
    rfl
  simp only [h,localError_noise]
  change ∑ y, P.weight x σ * U.mass y * P.localError v x σ = _
  rw [← Finset.sum_mul,← Finset.mul_sum,U.total,mul_one]

theorem Small.noise {P : Sensor A c L} {V : Finset Site} {ε : ℝ}
    (h : P.Small n V ε) : (P.pair (Sensor.noise b c L)).Small n V ε := by
  intro v hv
  rw [average_noise]
  exact h v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor
end
