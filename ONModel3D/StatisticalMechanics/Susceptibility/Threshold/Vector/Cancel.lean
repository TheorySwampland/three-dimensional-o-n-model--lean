module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Amplitude

/-! Cancellation at the first magnetic energy and at its axial descendant.
The scalar is kept at the origin. Moving the magnetic point gives a coefficient
`(2Δ-d)c/(2Δ)` in the axial channel and `c` in the leading channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Planar.Stress
open Planar.Stress.Insertion.Radial hiding pole
open Dose.Leg
open Dose.Leg.Insert (site site_inside site_ne)
open Heated.Rigid.Axial (Line Signature plain point_deviation)
open Filter QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d c : ℝ} {i j : Fin 3} {x y : Magnetic K Δ}

def degree (Δ : ℝ) (b : Bool) := if b then Δ + 1 else Δ

def coefficient (Δ d c : ℝ) (b : Bool) := if b then (2*Δ-d)*c/(2*Δ) else c

theorem coefficient_lt (hΔ : 0 < Δ) (hd : 0 < d) (hc : 0 < c) :
    coefficient Δ d c true < coefficient Δ d c false := by
  change (2*Δ-d)*c/(2*Δ) < c
  rw [div_lt_iff₀ (by positivity)]
  nlinarith only [mul_pos hd hc]

/-- The odd difference uses a half-turn which reverses the chosen axis. -/
def remainder (i : Fin 3) (x : Magnetic K Δ) (d c : ℝ) (b : Bool) : Magnetic K Δ :=
  let z := x - coefficient Δ d c b • pole K Δ (site i)
  if b then deviation (pair i).1 z else z

private theorem discard {p : ℝ} {v : Magnetic K Δ}
    (hx : x ∈ sector p v) (hy : y ∈ sector p v) (a : ℝ)
    (he : ⟪x,v⟫_ℝ = a * ⟪y,v⟫_ℝ) :
    x - a • y ∈ (Band (magneticExtension K) Δ p)ᗮ := by
  have h : x - a • y - ⟪x - a • y,v⟫_ℝ • v ∈ (Band (magneticExtension K) Δ p)ᗮ :=
    (sector p v).sub_mem hx ((sector p v).smul_mem a hy)
  rwa [inner_sub_left,real_inner_smul_left,he,sub_self,zero_smul,sub_zero] at h

private theorem read_odd (L : Line K Δ i) (hij : i ≠ j) (x : Magnetic K Δ) :
    ⟪deviation j x,L.v⟫_ℝ = ⟪x,L.v⟫_ℝ := by
  rw [deviation,real_inner_smul_left,inner_sub_left,L.geometry.component,
    axial_flip L.belongs hij,inner_neg_right]
  ring

private theorem leading (L : Line K Δ i) (hx : Signature i x d c) :
    ⟪x,Planar.Stress.Fusion.Odd.Magnet.state K Δ 0⟫_ℝ =
      c * ⟪pole K Δ (site i),Planar.Stress.Fusion.Odd.Magnet.state K Δ 0⟫_ℝ := by
  have hp := (L.anchor (pair_ne i).1 (plain L.geometry i)).1
  have hs := (L.anchor (pair_ne i).1 hx).1
  apply mul_left_cancel₀ (left_ne_zero_of_mul (hp.trans_ne one_ne_zero))
  rw [hs,mul_left_comm _ c,hp,mul_one]

private theorem descendant (L : Line K Δ i) (hx : Signature i x d c) :
    ⟪x,L.v⟫_ℝ = coefficient Δ d c true * ⟪pole K Δ (site i),L.v⟫_ℝ := by
  have hp := (L.anchor (pair_ne i).1 (plain L.geometry i)).2
  have hs := (L.anchor (pair_ne i).1 hx).2
  rw [← mul_assoc,zero_sub,neg_neg,mul_one] at hp
  rw [← mul_assoc,neg_sub] at hs
  apply mul_left_cancel₀ (left_ne_zero_of_mul (hp.trans_ne (mul_pos two_pos L.pos).ne'))
  rw [hs,mul_left_comm _ (coefficient Δ d c true), hp]
  exact (div_mul_cancel₀ _ (mul_pos two_pos L.pos).ne').symm

/-- The whole closed energy band cancels, including the endpoint. -/
theorem cancellation (L : Line K Δ i)
    (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1))) (hu : Δ < 1)
    (hx : Signature i x d c) (hr : x ∈ realSpan K Δ) (ht : Balanced (pair i).2 x)
    (b : Bool) : remainder i x d c b ∈ (Band (magneticExtension K) Δ (degree Δ b))ᗮ := by
  have hp := pole_real (K := K) (Δ := Δ) (site_ne i) (site_inside i)
  cases b with
  | false => exact discard (L.center hr) (L.center hp) c (leading L hx)
  | true =>
    let j := (pair i).1
    let k := (pair i).2
    have hij : i ≠ j := (pair_ne i).1
    have hik : i ≠ k := (pair_ne i).2
    have hjk : j ≠ k := (pair_lt i).ne
    obtain ⟨w,hw,he,_,hs⟩ := L.geometry.descendant hf L.pos hu L.center k
    have h₁ := L.geometry.filtered L.pos hij.symm hjk hik hr ht L.eigen L.leading hw he hs
    have h₂ := L.leading (point_deviation L.geometry hij)
    have h := discard h₁ h₂ (coefficient Δ d c true)
      (by rw [read_odd L hij,read_odd L hij,descendant L hx])
    have h₃ : remainder i x d c true =
        deviation j x - coefficient Δ d c true • deviation j (pole K Δ (site i)) := by
      simp only [remainder,ite_true,deviation,map_sub,map_smul,j]
      module
    rw [h₃]
    exact h

theorem vanishing (L : Line K Δ i)
    (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1))) (hu : Δ < 1)
    (hx : Signature i x d c) (hr : x ∈ realSpan K Δ) (ht : Balanced (pair i).2 x)
    (b : Bool) :
    Tendsto (fun t => normalized (magneticExtension K) Δ (degree Δ b) t
      (remainder i x d c b)) (𝓝[>] 0) (𝓝 0) := by
  have he : 0 ≤ degree Δ b := by have := L.pos; unfold degree; split <;> positivity
  exact Planar.Stress.Fusion.Odd.Threshold.vanish L.geometry.conformal L.geometry.bounded he
    (cancellation L hf hu hx hr ht b)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
