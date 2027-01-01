module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Rated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Restore

/-! Each actual raw reference pair calibrates a wall forecast of the displaced unit spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical Reference Filter Real
open Survey (Index extentBox axis span shell thickness core)
open Contact (Parcel)
open Magnetic.Word.Cross (gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g H j D N L k : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark} {q : Spacing}
local notation "H₀" => thickness 4 j
local notation "B₀" => extentBox m j

open Selection.Observation.Estimate
variable {α c κ B : ℝ} {d : ℕ}

open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Rigid (axialUnit)
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.WallGate.Door (predict)
open Recovery.Letter
open NonGaussian

variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {ψ : RealTest} {e : Tag.Gain} {ξ τ C u : ℝ} {a : Signal.Mark}
    {P : Sensor (A × Tag.Bits) 0 L}

def Charged (hν : IsFreeBoundaryState betaChi ν) (P : Sensor (A × Tag.Bits) 0 L)
    (m g j : ℕ) (a : Signal.Mark) (q : Spacing) (B κ c u : ℝ) : Prop :=
  let N := span m g (thickness 4 j) a L
  0 < u ∧ (√u)⁻¹ ≤ exp (κ*j) ∧
    ∀ x ∈ box (10*width L), ∀ i,
      let y := (axialUnit hν q).val • spinAt x i
      Cube.Good N (predict N y) B ∧
      Cube.Good N ((√u)⁻¹ • predict N (Tag.average P i) - predict N y) (B*exp (-c*j))

set_option maxHeartbeats 600000 in
theorem charge (hc : Cube.Cost ν C) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (ht : Tariff hν ψ e ξ τ (rangeFactor m g) α B d)
    (hd : 1 ≤ d) (hl : d ≤ L) (hp : Chain.Admissible ν ψ e ξ τ P)
    (ha : Rated m g j L d α c B κ a) (hc' : 0 < c)
    (hs : loss C B * exp (-c*j) ≤ 1/2)
    (hq : |q.val⁻¹ / width L - (a.2.1:ℝ)| ≤ 1)
    (hu : u = pair ν (Tag.average P 0) (Tag.average P 0) (a.2.1 * width L)) :
    Charged hν P m g j a q (budget C B) κ c u := by
  let N := span m g H₀ a L
  have h₀ := ha.slack
  have h₁ := distance ha.left ha.right (by omega) hq
  have hv := ht P hl hp ha.ready ha.slack h₁.1 h₁.2.1 ha.gain ha.offset
  have hL : L ≤ N := (Nat.le_mul_of_pos_left _ hd).trans ha.ready
  have h₂ := hv.restore hc hC hB ((hd.trans hl).trans hL) h₀ hL ha.left h₁.2.2
    (exp_pos _).le (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le)
      (Nat.cast_nonneg _))) hs (hp.1.vector.continuous _) (hp.1.vector.support _) hu
  exact ⟨h₂.1,h₂.2.1.trans ha.upper,h₂.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
