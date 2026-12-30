module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Account
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Account
import Mathlib.Tactic.Ring

/-! The retained report drops the near-plane sites. The second screen pays for their removal up to a positive power of the deleted volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained

open Finset StatisticalMechanics UniqueCFT.Entropy Critical NonGaussian
open Scaling.Equator.Window Ramp
open Scaling.Equator.Window.Bridge (tags)
open Scaling.Equator.Arm.Opening.Guard (Flat)

open Opening.Block.Fit (generate submodular)
open StatisticalMechanics.PhaseDiagram

variable {P Q Z : Finset Site} {Y U D W : Panel}

theorem drop_screen (β : Length.Band) (X : ℝ) (hSplit : U.read ∪ D.read = Y.read)
    (hP : Disjoint P Y.support) (hDW : Disjoint D.support W.support) :
    cmi (White.H (XY.freeState β) X) (truth P) (truth Z ∪ U.read) (truth Q) ≤
      cmi (White.H (XY.freeState β) X) (truth P) (truth Z ∪ Y.read) (truth Q) +
      cmi (White.H (XY.freeState β) X) (truth P) (truth Z ∪ W.read) (truth Y.support) +
      cmi (White.H (XY.freeState β) X) W.read (truth Z ∪ U.read) D.read := by
  have hPrivate : cmi (White.H (XY.freeState β) X) (truth P) ((truth Z ∪ W.read) ∪ truth Y.support)
      (U.read ∪ D.read) = 0 := by
    rw [hSplit]
    have hg : ∀ i ∈ sites Y.read, Sum.inl i ∈ (truth Z ∪ W.read) ∪ truth Y.support := by
      rw [sites_read]
      exact fun i hi => mem_union_right _ ((mem_truth i Y.support).mpr hi)
    rw [cmi,generate β X hg,generate β X (fun i hi => mem_union_right _ (hg i hi))]
    ring
  have h₁ := reveal (submodular β X) (truth_read P D) (truth Q) (truth Z ∪ U.read)
  rw [union_assoc,hSplit] at h₁
  have h₂ := reveal (submodular β X) (read_disjoint hDW) (truth P) (truth Z ∪ U.read)
  rw [cmi_symm (White.H (XY.freeState β) X) D.read (truth Z ∪ U.read) (truth P),cmi_symm (White.H (XY.freeState β) X) D.read _ W.read,
    cmi_symm (White.H (XY.freeState β) X) D.read ((truth Z ∪ U.read) ∪ W.read) (truth P)] at h₂
  have h₃ := process (submodular β X) (truth_disjoint hP) (truth_read P U) hPrivate
  rw [show (truth Z ∪ W.read) ∪ U.read = (truth Z ∪ U.read) ∪ W.read by ac_rfl] at h₃
  linarith only [h₁,h₂,h₃]

theorem thin_screen (htw : Current.BoundedTwist) {M : ℝ} (hM : 0 < M) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ {r : ℕ}, 1 ≤ r → ∀ β : Length.Band, (r:ℝ)*Thermal.m β ≤ 1 →
        ∀ {c : Site} {P Q Z : Finset Site} {Y U D W : Panel}
        {ε δ X H : ℝ},
        0 < X → 0 ≤ H → H/X ≤ M/boxSum (XY.freeState β) r → Flat Z →
        U.Fits (move c (box (7*r))) H → D.Fits (move c (box (7*r))) H →
        W.Fits (move c (box (7*r))) H →
        Disjoint (tags U) (tags W) → Disjoint (tags U) (tags D) →
        Disjoint (tags W) (tags D) →
        Disjoint P Y.support → Disjoint D.support W.support →
        U.read ∪ D.read = Y.read → 0 ≤ δ → (D.support.card:ℝ) ≤ δ*(r:ℝ)^3 →
        cmi (White.H (XY.freeState β) X) (truth P) (truth Z ∪ Y.read) (truth Q) ≤ ε →
        cmi (White.H (XY.freeState β) X) (truth P) (truth Z ∪ W.read) (truth Y.support) ≤ ε →
        cmi (White.H (XY.freeState β) X) (truth P) (truth Z ∪ U.read) (truth Q) ≤ 2*ε+C*δ^η := by
  obtain ⟨C,η,hC,hη,hTouch⟩ := small_scaled htw hM
  refine ⟨C,η,hC,hη,?_⟩
  intro r hr β hm c P Q Z Y U D W ε δ X H hX hH hScale hZ hu hd hw huw hud hwd hp hdw hSplit hδ hCard h₁ h₂
  have h₀ := drop_screen (Q := Q) (Z := Z) β X hSplit hp hdw
  have h₃ := hTouch hr β hm hX hH hScale hZ hw hd hu huw hud hwd hδ hCard
  linarith only [h₀,h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained
