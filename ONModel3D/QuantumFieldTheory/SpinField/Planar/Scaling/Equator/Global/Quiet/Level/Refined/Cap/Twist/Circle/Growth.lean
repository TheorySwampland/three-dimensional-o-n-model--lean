module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Circle.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The growth hypothesis of the unit-disk estimate follows
from the regional detection theorem. Only the vacuum decrease
in the relative thickness remains to be supplied for this node. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle

open Real Set Metric
open Twist.Fan (Strip Step Panel point angle)
open Refined.Piece (Edge edge)
open Refined.Clearance (Family)
open scoped ComplexConjugate

variable {u p q s w a t b r R : ℝ} {z y : ℂ} {k n j : ℕ}
    {K : Finset (ℂ × ℝ)}

open Twist.Fan (radius before after)
open Refined.Blend (Growth)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {c : ℝ}

theorem growth (hm : Seamless M) (hv : Read.Dyadic.Detects M Ω)
    (hc : c ∈ Ioc (0:ℝ) (1/16)) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ {u R : ℝ} {k N n j : ℕ},
      0 < k → Fan.width k 0 ≤ ε → 0 < u → u ≤ 1/8 →
      Fan.Height k N c u → n ≤ N → j < count k n → R ∈ Icc (128:ℝ) 129 →
      prepared M Ω (radius u 1) (radius u 2) u R k n j
        (A * Log.loss u 30 * (Fan.relative N n)^(-(2:ℝ))) := by
  obtain ⟨ε,A,hε,hA,hp⟩ := price hm hv
  have hs := hc.1
  refine ⟨ε,A*(2/c)^2,hε,by positivity,?_⟩
  intro u R k N n j hk hw hu hl hh hn hj hR
  have ht := Packet.relative hu (Fan.positive hk n) (Fan.relative_mem N n).1
    (hh.controls hn).1 hc.1 hA.le
  intro d hd Y hY hb he
  exact (hp hk hw hu hl hc.2 hh hn hj hR d hd Y hY hb he).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ht (by positivity)))

def vacuum (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (p q R : ℝ)
    (k n j : ℕ) (C : ℝ) : Prop :=
  let W := Fan.window k R
  let E := before p q (angle k n j) (Fan.parent W n j)
  let F := after p q (angle k n j) (Fan.width k n) (W n j)
  chargeAt Ω (M (E ∩ F)) (UniqueCFT.Entropy.PulseWord.Algebra.join (M (E ∩ F)) (M (E \ closure F))) (M (F \ closure E)) ≤
    ENNReal.ofReal C

omit [TopologicalSpace.SeparableSpace H] in
theorem costs {N : ℕ} {A B e : ℝ}
    (h : prepared M Ω (radius u 1) (radius u 2) u (Exact.multiplier t) k n j
      (A * Log.loss u 30 * (Fan.relative N n)^(-(2:ℝ))))
    (v : vacuum M Ω (radius u 1) (radius u 2) (Exact.multiplier t) k n j
      (B * Log.loss u 30 * (Fan.relative N n)^(4*e))) :
    Mesh.Costs M Ω k N n j u t A B 2 e 30 := ⟨h,v⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle
end
