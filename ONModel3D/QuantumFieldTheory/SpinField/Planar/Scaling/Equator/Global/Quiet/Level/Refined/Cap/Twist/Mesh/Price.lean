module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Loss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conditional term on the finite table has the required
unit-disk price once the estimates on its actual three regions
are supplied in the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh

open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (scaling disk disk_dilate)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Entropy.Pulse (planeNet)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {u w σ d l : ℝ} {k N n j : ℕ}

open Thermal.Dose.Transport.Physical
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open UniqueCFT.Geometry.Wedge (Flow)
open scoped ENNReal
open Twist.Fan (radius angle before after)

variable [TopologicalSpace.SeparableSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {L : VonNeumannAlgebra H} {P : Set H}
    {J C : Conjugation H} {r : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {m : H →L[ℂ] H} {b e c t : ℝ}

local notation "D" => planeNet G.net
def Costs (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (k N n j : ℕ)
    (u t A B b e : ℝ) (i : ℕ) : Prop :=
  let W := Fan.window k (Exact.multiplier t)
  let E := before (radius u 1) (radius u 2) (angle k n j) (Fan.parent W n j)
  let F := after (radius u 1) (radius u 2) (angle k n j) (Fan.width k n) (W n j)
  let X := M (E ∩ F)
  let Y := M (E \ closure F)
  let Z := M (F \ closure E)
  Blend.Growth (M (Sheet.frame k u n j)) Ω X Y Z
    (A * Log.loss u i * (Fan.relative N n)^(-b)) 30 ∧
    chargeAt Ω X (join X Y) Z ≤ ENNReal.ofReal (B * Log.loss u i * (Fan.relative N n)^(4*e))

variable (S : Space G T V) (h : Speed G T) (K : Kinematics G)
    (g : Stage M L P G.vacuum J C r p)
    (a : Heated M L P C (unitRadial J r p) m)
    (q : Reading (M (disc 1)) G.vacuum J r p)

include S K g a in
theorem price (hc : Corner.Circles G) (hm : Seamless D) (hΩ : ‖G.vacuum‖ = 1)
    (hu : M (disc 1) = disk G 1) (hd : 0 < d) (he : 0 < e) (hb : 0 ≤ b)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (i : ℕ) :
    ∃ R ≥ (0:ℝ), ∀ {u t σ c : ℝ} {k N n j : ℕ},
      Setting D k N (radius u 1) (radius u 2) u t c → |σ| = 1 → n ≤ N → j < count k n →
      Costs D G.vacuum k N n j u t A B b e i →
      Twist.Price.Bounded q (Sheet.normalize h V σ u k n j)
        (Mesh.charge D G.vacuum k (radius u 1) (radius u 2) t n j)
        d (R * Log.loss u i * (Fan.relative N n)^e) := by
  obtain ⟨K',hK,hw⟩ := Twist.Price.disk g a q hd he hb
  have hp := zero_le_one.trans hK
  refine ⟨2 * Twist.Price.amount A B K' d 30,
    mul_nonneg zero_le_two (Twist.Price.amount_nonneg hA hB hp _ _),?_⟩
  intro u t σ c k N n j hs hσ hn hj hFee
  obtain ⟨h₁,h₂⟩ := hFee
  have hh := hs.strip.positive
  have hR := Exact.multiplier_range hs.choice.index
  have hy := Fan.panel hs.strip hs.positive hs.small hs.height hn hj hR.1
  have h₃ := Sheet.normalize_support K S h hc hm hσ hh hs.positive n j
  rw [← hu] at h₃
  have hi := contains hm (fun z hz =>
    Sheet.arm hs.positive hs.small hh hs.strip.narrow hs.height hn hj hR z hz
      (Metric.mem_closedBall_self (by positivity)))
  have hL : 0 ≤ Log.loss u i := by unfold Log.loss; positivity
  have hv := hw _ (Fan.relative_mem N n) (Sheet.normalize h V σ u k n j)
    (Sheet.normalize_vacuum S h σ u k n j) h₃ hΩ hi h₁ (triple hm hy)
    (mul_nonneg hA hL) h₂ (mul_nonneg hB hL)
  refine hv.mono ?_
  have ht := (Fan.relative_mem N n).1
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Twist.Price.amount_loss u 30 i d hp A B) zero_le_two)
      (Real.rpow_nonneg ht.le e)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh
end
