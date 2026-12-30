module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Geometry.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Geometry.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.OffPlane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! At the thermal mass scale both a retained planar record and the empty
record have a report supported in fixed boxes away from the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram Critical QFTInfra.Foundation
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Arm.Opening.Guard (Flat)
open NonGaussian (boxSum)
open Equator.Plane (place)
open Equator.Prior.Square (below)
open Equator.Window.Ramp (Panel truth)
open Equator.Loop.Time.Lower.Rectangle (sampled_support fixed_screen_box off_plane_boxes)
open Planar.Recovery (location)
open Planar.Recovery.Block
open Planar.Recovery.Block.Screen (region)
open Planar.Recovery.Block.Unit (Rectangular)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {S : LatticeFamily} {β : ℕ → Length.Band} {a z : ℕ → Spacing} {μ : FieldLaw 2}
    (h : Reheat.Realization S β a z μ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

include h ht he in
theorem buffered_retained
    {F X : Set ℂ} (hF : Sweep.Window F) (hX : Sweep.Window X) (ho : IsOpen X)
    (hFX : closure F ⊆ X) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (Dpos Dneg : Set (Point 2)) (ℓ : ℝ),
      0 < ℓ ∧ Rectangular Dpos ∧ Rectangular Dneg ∧
      (∀ y ∈ Dpos, ∀ z ∈ Dneg ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
      (∀ y ∈ Dneg, ∀ z ∈ Dpos ∪ {x : Point 2 | x 0 = 0}, ℓ ≤ dist y z) ∧
      ∀ᶠ i in atTop, ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell →
        let N := Real.exp (t i)
        let b : Spacing := ⟨N⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
        let A := (sites ω (magnify N F)).image place
        ∃ V : Finset Site, V.image below ⊆ sites ω (magnify N X) ∧
          ∀ (e : Site × Site) (B Z : Finset Site), Disjoint V B → Flat Z →
            Z ∩ V = (rect e \ (A ∪ B)) ∩ V →
              ∃ (x : ℝ) (R : Panel),
                (R.support : Set Site) ⊆ (location b ⁻¹' Dpos) ∪ (location b ⁻¹' Dneg) ∧
                cmi (Equator.Window.Ramp.White.H (XY.freeState (β i)) x)
                  (truth B) (truth Z ∪ R.read) (truth A) ≤ τ := by
  obtain ⟨J,hJ,hs⟩ := sampled_support hF hX ho hFX
  have hJ₁ : 0 < J := by omega
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ₁
  obtain ⟨C,hC,hbox⟩ := fixed_screen_box hF hJ₁
  obtain ⟨H,δ,hH,hδ,hrep⟩ := uniform Current.bounded_twist (Guard.Transfer.bound Current.bounded_twist)
    (Cover.count C 400) (τ/4) (by positivity)
  obtain ⟨w,hw,hw',htrim⟩ := trim_reports Current.bounded_twist hC hH hτ
  obtain ⟨Dpos,Dneg,ℓ,hℓ,hpos,hneg,hgapPos,hgapNeg,hboxes⟩ := off_plane_boxes hJ₁ hC hw hw'
  have hN : Tendsto (fun i => Real.exp (t i)) atTop atTop := Real.tendsto_exp_atTop.comp ht
  have hdiv : Tendsto (fun N : ℝ => N/(J:ℝ)) atTop atTop := by
    simpa only [div_eq_inv_mul,id_eq] using tendsto_id.const_mul_atTop (inv_pos.mpr hJ')
  have hf : Tendsto (fun i => ⌊Real.exp (t i)/(J:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hdiv.comp hN)
  refine ⟨Dpos,Dneg,ℓ,hℓ,hpos,hneg,hgapPos,hgapNeg,?_⟩
  filter_upwards [hf.eventually hrep,hf.eventually htrim,hf.eventually_ge_atTop 1,
    hN.eventually_ge_atTop (J:ℝ),radius_mass h he 1 hJ₁ hδ,radius_mass h he C hJ₁ zero_lt_one]
    with i hscreen ht' hr hNJ hm hm' ω hω
  rw [one_mul] at hm
  let N := Real.exp (t i)
  have hN₀ := Real.exp_pos (t i)
  let A := (sites ω (magnify N F)).image place
  let r := ⌊N/(J:ℝ)⌋₊
  let V := region A (800*r)
  have hroom : V ⊆ move 0 (box (C*r)) := hbox N hNJ ω hω (Set.Subset.rfl)
  refine ⟨V,hs J le_rfl N hN₀ ω,?_⟩
  intro e B Z hB hZ hbase
  obtain ⟨Y,W,hY,hW,hd,h₁,h₂⟩ :=
    buffered_reports (β i) hr e hroom hB hbase (hscreen (β i) hm)
  obtain ⟨U,hU,hthin,hε⟩ := ht' (β i) hm' hroom hZ hB.symm hY hW hd h₁ h₂
  exact ⟨boxSum (XY.freeState (β i)) r,U,fun x hx =>
    hboxes N hN₀ hNJ x (hroom (hU.1 hx)) (hthin x hx),hε⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained
end
