module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Bridge.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the two physical generator values with the geometric
charge of the two cap references and of the common uniform field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Bridge

open Critical Critical.Interaction Filter Real Set MeasureTheory NonGaussian
open Collision (State)
open Split (flux)
open Collar (Setup shape leak singleLoss pairLoss upper)
open Mass (cost frontCost backCost)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ a κ c l T m s ε C r L K : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "d" => (3-Δ)
local notation "A" => upper d κ T
local notation "V" => Split.Reading u₀ A T
local notation "P₀" => Band.pressure u₀ A

open Loop.Source (strength)

include hc hz in
theorem cap_reading (h : Setup u₀ κ l T m s ε C r L) (hcos : |c| ≤ κ) :
    Nonempty (V (cap d c)) := by
  have hf := Collar.bound (cap_bound h.degree.le h.angle hcos) h.angle h.source.le
  obtain ⟨X,hX⟩ := hf.reads u₀ h.dim
  obtain ⟨φ,hφ,hb⟩ := Mean.exists_of_upper hν hS hp hQ hd hc hz
    (zero_le_one.trans h.large) hf hX
  have hx := Density.double hz h.dim hf (fun x => by
    rw [← Radial.raw_eq,← Radial.raw_eq,Sphere.reflection_radius]) hX
  exact ⟨⟨_,φ,hx,hφ,hb⟩⟩

def Realized (hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ) (κ T s : ℝ) (Z : ℝ → ℝ) :=
  ∀ c, |c| ≤ κ → ∃ (v : Split.Reading hu (upper (3-Δ) κ T) T (bridge (3-Δ) c s))
    (w : Split.Reading hu (upper (3-Δ) κ T) T (shape (3-Δ) c s)), Z c = flux v - flux w

include hc hz in
theorem actual {θ R : ℝ} {Z : ℝ → ℝ} (h : Setup u₀ κ l T m s ε C r L) (hm : 2 ≤ m)
    (hu : Seam.Uniform d κ K) (hcos : |cos θ| ≤ κ)
    (hθ : θ ∈ Ioo 0 π) (hR : 0 < R) (hT : strength (1/d) R θ = T)
    (hZ : Realized u₀ κ T s Z) :
    |Z (cos θ) + Z (-cos θ) - (charge (Sphere.free u₀) Δ R θ + charge (Sphere.free u₀) Δ R (π-θ) -
      2 * charge (Sphere.free u₀) Δ T (π/2))| ≤ price u₀ K κ T s ε C r L := by
  have hδ := prepare_dimension hν hS hp hQ hd
  have hr := (Sphere.calibrate hν hS hp hQ hd).2.2
  have hf := (Rigid.Special.Interior.system hν hS hp hQ hd hc).normalized
  have hcos' : |-cos θ| ≤ κ := (abs_neg _).trans_le hcos
  obtain ⟨v,w,hv⟩ := hZ _ hcos
  obtain ⟨v',w',hv'⟩ := hZ _ hcos'
  obtain ⟨q⟩ := cap_reading hν hS hp hQ hd hc hz h hcos
  obtain ⟨q'⟩ := cap_reading hν hS hp hQ hd hc hz h hcos'
  obtain ⟨q₀⟩ := cap_reading hν hS hp hQ hd hc hz h
    (abs_zero.trans_le ((abs_nonneg _).trans hcos))
  have he (u b : ℝ) (hu : 0 < u) (hb : b ∈ Ioo 0 π) :
      ∀ a : Split.Reading u₀ A (strength (1/d) u b) (cap d (cos b)),
        flux a = charge (Sphere.free u₀) Δ u b :=
    Charge.value hf hr hz hδ hu hb
  have he₁ := he R θ hR hθ
  have he₂ := he R (π-θ) hR ⟨sub_pos.mpr hθ.2,sub_lt_self _ hθ.1⟩
  have he₃ := he T (π/2) h.source ⟨pi_div_two_pos,half_lt_self pi_pos⟩
  rw [hT] at he₁
  rw [show strength (1/d) R (π-θ) = T by rw [strength,sin_pi_sub]; exact hT,
    cos_pi_sub] at he₂
  rw [show strength (1/d) T (π/2) = T by rw [strength,sin_pi_div_two,one_rpow,mul_one],
    cos_pi_div_two] at he₃
  rw [hv,hv',← he₁ q,← he₂ q',← he₃ q₀]
  exact estimate hν hS hp hQ hd hf hz h hm hu hcos v v' w w' q q' q₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Bridge
end
