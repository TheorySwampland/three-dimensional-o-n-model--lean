module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Relay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A small cube and the outside of a large one after a planar record. One
relay is placed next to either end. The remaining information is between two
panels at far apart scales, which are almost independent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos)
open UniqueCFT.Entropy (cmi)
open Window
open Window.Ramp (Panel truth)
open Window.Ramp.White (table)
open Window.Bridge (panelUnit)
open Prior.Sheet (Covered Graph)
open Stress.Fixed.Construction.Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem Flat.covered {J : Finset Site} (h : Flat J) : Covered 1 1 J := by
  refine ⟨fun _ => Graph.upright (fun _ _ => 0) (fun u v u' v' => ?_),fun x hx => ⟨0,?_⟩⟩
  · rw [sub_self,abs_zero]
    positivity
  refine Graph.near_upright.mpr ?_
  rw [h x hx]
  simp

/-- Relays at two scales leave only the information between their panels. -/
theorem corner_of_relay (hν : IsFreeBoundaryState betaChi ν) (h : Relay hν) : Corner ν := by
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨L,c,hL,hc,hr⟩ := h 1 1 (ε/3) he
  obtain ⟨k,hk,hx⟩ := Corner.cross hν hL hc he
  refine ⟨2*k,?_⟩
  have ht : Tendsto (fun r : ℕ => k*r) atTop atTop :=
    tendsto_id.const_mul_atTop' (show 0 < k by omega)
  filter_upwards [hr,ht.eventually hr,hx] with r h₁ h₂ h₃ o J P Q hJ hP hQ
  obtain ⟨Y,hY,hy,hs⟩ := h₁ o J hJ.covered
  obtain ⟨Z,hZ,hz,hs'⟩ := h₂ o J hJ.covered
  have hk₂ : 2*r ≤ k*r := Nat.mul_le_mul_right r (by omega)
  have hbig : Disjoint Q (move o (box (2*(k*r)))) := by rwa [← mul_assoc]
  have hmid : Disjoint Q (move o (box (2*r))) := hbig.mono_right (Corner.cube_le (by omega))
  have hYo : Y.support ⊆ move o (box (2*r)) := hY.1.trans sdiff_subset
  have hxr := boxSum_pos hν r
  have hxq := boxSum_pos hν (k*r)
  let T := table hν (boxSum ν (k*r))
  let U := panelUnit Y (boxSum ν r) (boxSum ν (k*r))
  have e₁ : cmi T.H (truth P) (truth J ∪ U.read) (truth Q) ≤ ε/3 := by
    have hi := Corner.cmi_name hν hxr.ne' hxq.ne' (truth P) (truth J ∪ Y.read) (truth Q)
    rw [image_union,Corner.name_truth,Corner.name_truth,Corner.name_truth,Corner.name_read] at hi
    exact hi.trans_le (hs P Q hP hmid)
  have e₂ : cmi T.H (truth Y.support) (truth J ∪ Z.read) (truth Q) ≤ ε/3 :=
    hs' Y.support Q (hYo.trans (Corner.cube_le hk₂)) hbig
  have e₃ : cmi T.H U.read (truth J) Z.read ≤ ε/3 :=
    h₃ o J Y Z ⟨hYo,hY.2⟩ hZ hy hz
  have hd : Disjoint U.support Z.support := by
    refine disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hZ.1 hx')).2 ?_
    exact Corner.cube_le hk₂ (hYo hx)
  have hPQ : Disjoint P Q := (hmid.mono_right (hP.trans (Corner.cube_le (by omega)))).symm
  have hm : cmi T.H (truth P) (truth J ∪ U.read ∪ truth Q) (∅ ∪ truth Q) = 0 := by
    refine T.private_channels _ fun i hi => ?_
    rw [empty_union,Ramp.sites_truth] at hi
    exact mem_union_right _ ((Ramp.mem_truth i Q).mpr hi)
  have hn : cmi T.H (truth Q) (truth J ∪ Z.read ∪ truth Y.support) (∅ ∪ U.read) = 0 := by
    refine T.private_channels _ fun i hi => ?_
    rw [empty_union,Ramp.sites_read] at hi
    exact mem_union_right _ ((Ramp.mem_truth i Y.support).mpr hi)
  have hb := Ramp.two_ends T.ssa (Ramp.truth_disjoint hPQ)
    (Ramp.truth_disjoint (hmid.mono_right hYo)) (disjoint_empty_right _)
    (disjoint_empty_right _) (Ramp.truth_read Q U) (Ramp.read_disjoint hd) hm hn
  rw [union_empty] at hb
  rw [← T.exact_cost]
  linarith only [hb,e₁,e₂,e₃]

theorem corner (hν : IsFreeBoundaryState betaChi ν) : Corner ν :=
  corner_of_relay hν (Prior.Sheet.relay hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
