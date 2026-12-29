module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Faces
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Relay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The two buffers are chosen after specifying the entire graph cover.
Separation of the panels is independent of the number of graphs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open Equator
open Equator.Arm.Opening.Guard.Corner

open MeasureTheory Filter Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos)
open UniqueCFT.Entropy (cmi)
open Window
open Window.Ramp (Panel truth)
open Window.Ramp.White (table)
open Window.Bridge (panelUnit)
open Stress.Fixed.Construction.Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem covered_corner (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) (b : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ r : ℕ in atTop,
      ∀ (o : Site) (J P Q : Finset Site), Prior.Sheet.Covered k b J →
        P ⊆ move o (box r) → Disjoint Q (move o (box (m*r))) → Report.Layer.cmi ν J P Q ≤ ε := by
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨L,c,hL,hc,hr⟩ := Prior.Sheet.relay hν k b (ε/3) he
  obtain ⟨k,hk,hx⟩ := cross hν hL hc he
  refine ⟨2*k,?_⟩
  have ht : Tendsto (fun r : ℕ => k*r) atTop atTop :=
    tendsto_id.const_mul_atTop' (show 0 < k by omega)
  filter_upwards [hr,ht.eventually hr,hx] with r h₁ h₂ h₃ o J P Q hJ hP hQ
  obtain ⟨Y,hY,hy,hs⟩ := h₁ o J hJ
  obtain ⟨Z,hZ,hz,hs'⟩ := h₂ o J hJ
  have hk₂ : 2*r ≤ k*r := Nat.mul_le_mul_right r (by omega)
  have hbig : Disjoint Q (move o (box (2*(k*r)))) := by rwa [← mul_assoc]
  have hmid : Disjoint Q (move o (box (2*r))) := hbig.mono_right (cube_le (by omega))
  have hYo : Y.support ⊆ move o (box (2*r)) := hY.1.trans sdiff_subset
  have hxr := boxSum_pos hν r
  have hxq := boxSum_pos hν (k*r)
  let T := table hν (boxSum ν (k*r))
  let U := panelUnit Y (boxSum ν r) (boxSum ν (k*r))
  have e₁ : cmi T.H (truth P) (truth J ∪ U.read) (truth Q) ≤ ε/3 := by
    have hi := cmi_name hν hxr.ne' hxq.ne' (truth P) (truth J ∪ Y.read) (truth Q)
    rw [image_union,name_truth,name_truth,name_truth,name_read] at hi
    exact hi.trans_le (hs P Q hP hmid)
  have e₂ : cmi T.H (truth Y.support) (truth J ∪ Z.read) (truth Q) ≤ ε/3 :=
    hs' Y.support Q (hYo.trans (cube_le hk₂)) hbig
  have e₃ : cmi T.H U.read (truth J) Z.read ≤ ε/3 :=
    h₃ o J Y Z ⟨hYo,hY.2⟩ hZ hy hz
  have hd : Disjoint U.support Z.support := by
    refine disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hZ.1 hx')).2 ?_
    exact cube_le hk₂ (hYo hx)
  have hPQ : Disjoint P Q := (hmid.mono_right (hP.trans (cube_le (by omega)))).symm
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
