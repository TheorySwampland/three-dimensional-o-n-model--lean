module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Panel

/-! Compare a normalized magnetic marker with a uniformly bounded spin on its own Gibbs wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow

open Critical Reference MeasureTheory NonGaussian Filter Real
open Stress.Fixed Stress.Fixed.Construction
open WallGate.Door (predict)
open Mesh.Root.Block (width width_pos center)
open Survey (Index span thickness shell referenceMass surface)
open Contact (Parcel)
open Selection.Observation.Estimate
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg)
open Equator.Rigid (axialUnit)
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter
open Meet.Calibration (normalized)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m g j L k : ℕ} {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {P : Sensor (A × Tag.Bits) 0 L} {K : Channel (width m) (A × Tag.Bits)}
    {w : List Signal.Mark} {α C M U D c : ℝ}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "R₀" => referenceMass (K := K) (g := g) (H := H₀) Tag.mark w (Reference.Sensor.draw (reader P) ν)
local notation "Z₀" => M*(C*3)*(2*(C*Magnet.rangeFactor m g))

theorem point_leg (h : Magnet.Menu hν K P g j w U D c)
    (hb : 1 < width m) (hg : 8 ≤ g) (hh : 4 ≤ H₀)
    (hp : Parcel m g k j K w) (ha : Growth ν α C) (hc : Magnet.UniformCenter ν M) (hm : 0 < M)
    (i : Index w) :
    let a := w.get i
    let n := span m g H₀ a L
    0 < R₀ i ∧ ∃ F : Observable, (∀ σ, |F σ| ≤ Z₀) ∧
      Cube.Good n ((√(R₀ i))⁻¹ • predict n (Tag.average P a.2.2) - F) (U*exp (-c*j)) := by
  intro a n
  obtain ⟨hl,hu,hn,_⟩ := Magnet.span_size hb hg hh hp i L
  have hE : 0 < Survey.extentBox m j := by
    unfold Survey.extentBox
    have := width_pos m
    positivity
  have hs : 2*width L ≤ n := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2
      (Nat.sqrt_pos.mpr (Nat.mul_pos (by decide : 0 < 6) hE)))) hn
  have hn' : 2 ≤ n := (Nat.le_mul_of_pos_right _ (width_pos L)).trans hs
  have hh' : 0 < a.2.1 * width L := (Nat.mul_pos (by decide : 0 < 16)
    (show 0 < n by omega)).trans_le hl
  let q : Spacing := ⟨(↑(a.2.1 * width L) : ℝ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr hh')⟩
  have hq : |q.val⁻¹ / width L - (a.2.1:ℝ)| ≤ 1 := by
    have hw : (width L:ℝ) ≠ 0 := (Nat.cast_pos.mpr (width_pos L)).ne'
    simp only [q,inv_inv,Nat.cast_mul,mul_div_cancel_right₀ _ hw,sub_self,abs_zero,zero_le_one]
  obtain ⟨hr,ht,_⟩ := Magnet.distance hl hu hs hq
  have he := Magnet.unit_bound hν q ha (by omega : 1 ≤ n) hr ht
  obtain ⟨hz,_,hv⟩ := h i q hq
  refine ⟨hz,_,?_,(hv 0 (WallGate.origin_mem _) a.2.2).2⟩
  intro σ
  rw [Magnet.scaled,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (axialUnit hν q).property]
  refine (mul_le_mul_of_nonneg_left
    (Magnet.remote ha hc hm hn' (WallGate.origin_mem _) _ σ) (axialUnit hν q).property.le).trans ?_
  rw [mul_left_comm]
  have := ha.constant_pos
  exact mul_le_mul_of_nonneg_left he (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow
end
