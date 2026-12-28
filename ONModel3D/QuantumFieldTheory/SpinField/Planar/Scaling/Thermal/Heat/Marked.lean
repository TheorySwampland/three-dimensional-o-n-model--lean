module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridMagnetic

/-! The only new point readings required for the four columns are
ordinary single-heat covariances with the local magnetic word and
the two orientations of its product with the external dipole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Layer

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open Stress (position)
open Reheat (kernel)
open scoped Topology

theorem thermal_eq (w : Charge Site → ℝ) (x r : Charge Site) :
    Angle.thermal w r (w r) x = mark w x r := by
  rw [Angle.thermal,Angle.pair,mark,mul_comm (w r)]

theorem joint_eq (w : Charge Site → ℝ) (p x r : Charge Site) {z : ℝ}
    (hz : 0 < z) (τ : ℝ) (n : ℕ) :
    (z^(n+2) * τ * mark w (p*x) r + z^(n+2) * τ * mark w (p/x) r) / 2 /
        (z^2 * w p) =
      (lattice w p r (w r) τ (z^n) x).H := by
  trans (z^2 * (z^n * τ * (Angle.triple w p r x - w r * Angle.pair w p x))) /
    (z^2 * w p)
  · congr 1
    simp only [pow_add,mark,Angle.triple,Angle.pair]
    ring
  rw [mul_div_mul_left _ _ (sq_pos_of_pos hz).ne']
  simp only [lattice,div_eq_mul_inv]
  ring

def magnetic (P : FieldLaw 2) {n : ℕ} (s : Fin n → Bool)
    (y : Config 2 (n+2)) (U V W : ℝ) : Layer :=
  ⟨Sign.cosine P s (Sign.tail y), Sign.product P s y / kernel P (y 0 - y 1),
    U, (V+W)/2 / kernel P (y 0 - y 1)⟩

variable {n : ℕ} {ν : State} {S : LatticeFamily} {p : RealTest} {P : FieldLaw 2}
    {a : ℕ → Spacing} {β τ : ℕ → ℝ} {x : ℕ → Fin (n+2) → Site} {y : Config 2 (n+2)}
    {r : ℕ → Charge Site} {U V W : ℝ}

/-- The negative orientation can be measured as the quotient of
the external and local charge words. -/
theorem limit_of_mark (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (s : Fin n → Bool) (hi : Function.Injective y)
    (hx : Tendsto (fun i => position (a i) ∘ x i) atTop (𝓝 y))
    (hk : kernel P (y 0 - y 1) ≠ 0) :
    let A := fun i => Kernel.word (x i 0,x i 1)
    let X := fun i => Sign.charge s (Sign.tail (x i))
    let w := fun i => readCharge (freeState (β i))
    let z := fun i => (probeUnit ν S p (a i)).val
    Tendsto (fun i => z i ^ n * τ i * mark (w i) (X i) (r i)) atTop (𝓝 U) →
    Tendsto (fun i => z i ^ (n+2) * τ i * mark (w i) (A i * X i) (r i)) atTop (𝓝 V) →
    Tendsto (fun i => z i ^ (n+2) * τ i * mark (w i) (A i / X i) (r i)) atTop (𝓝 W) →
    Limit (fun i => lattice (w i) (A i) (r i) (w i (r i)) (τ i) (z i ^ n) (X i))
      atTop (magnetic P s y U V W) := by
  intro A X w z hu hv hw
  have ht : Tendsto (fun i => position (a i) ∘ Sign.tail (x i)) atTop (𝓝 (Sign.tail y)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hx i.succ.succ
  refine ⟨Sign.moving hν hS hp ha hb h s (Sign.tail_injective hi)
      (x := fun i => Sign.tail (x i)) ht,
    Sign.quotient_moving hν hS hp ha hb h s hi hx hk,?_,?_⟩
  · exact hu.congr fun i => congrArg (z i ^ n * τ i * ·) (thermal_eq (w i) (X i) (r i)).symm
  · have hd := Sign.denominator_moving hν hS hp ha hb h hi hx
    exact (((hv.add hw).div_const 2).div hd hk).congr fun i =>
      joint_eq (w i) (A i) (X i) (r i) (probeUnit ν S p (a i)).property (τ i) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Layer
