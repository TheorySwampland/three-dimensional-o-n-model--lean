module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Entropy

/-! The inner screen pays for omitting the near-plane outer report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset StatisticalMechanics UniqueCFT.Entropy Critical NonGaussian
open Scaling.Equator.Window Ramp
open Scaling.Equator.Window.Bridge (tags)
open Scaling.Equator.Arm.Opening.Guard (Flat)

variable {ν : Channel.State} {P Q Z : Finset Site} {Y U D W : Panel}

theorem drop_screen (T : Table ν) (hSplit : U.read ∪ D.read = Y.read)
    (hP : Disjoint P Y.support) (hDW : Disjoint D.support W.support) :
    cmi T.H (truth P) (truth Z ∪ U.read) (truth Q) ≤
      cmi T.H (truth P) (truth Z ∪ Y.read) (truth Q) +
      cmi T.H (truth P) (truth Z ∪ W.read) (truth Y.support) +
      cmi T.H W.read (truth Z ∪ U.read) D.read := by
  have hPrivate : cmi T.H (truth P) ((truth Z ∪ W.read) ∪ truth Y.support)
      (U.read ∪ D.read) = 0 := by
    apply T.private_channels
    intro i hi
    exact mem_union_right _ ((mem_truth _ _).mpr (by rwa [hSplit,sites_read] at hi))
  have h₁ := reveal T.ssa (truth_read P D) (truth Q) (truth Z ∪ U.read)
  rw [union_assoc,hSplit] at h₁
  have h₂ := reveal T.ssa (read_disjoint hDW) (truth P) (truth Z ∪ U.read)
  rw [cmi_symm T.H D.read (truth Z ∪ U.read) (truth P),cmi_symm T.H D.read _ W.read,
    cmi_symm T.H D.read ((truth Z ∪ U.read) ∪ W.read) (truth P)] at h₂
  have h₃ := process T.ssa (truth_disjoint hP) (truth_read P U) hPrivate
  rw [show (truth Z ∪ W.read) ∪ U.read = (truth Z ∪ U.read) ∪ W.read by ac_rfl] at h₃
  linarith only [h₁,h₂,h₃]

theorem thin_screen (hν : IsFreeBoundaryState betaChi ν) {M : ℝ} (hM : 0 < M) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ {r : ℕ}, 1 ≤ r → ∀ {c : Site} {P Q Z : Finset Site} {Y U D W : Panel}
        {ε δ X H : ℝ},
        0 < X → H/X ≤ M/boxSum ν r → Flat Z →
        U.Fits (move c (box (7*r))) H → D.Fits (move c (box (7*r))) H →
        W.Fits (move c (box (7*r))) H →
        Disjoint (tags U) (tags W) → Disjoint (tags U) (tags D) →
        Disjoint (tags W) (tags D) →
        Disjoint P Y.support → Disjoint D.support W.support →
        U.read ∪ D.read = Y.read → 0 ≤ δ → (D.support.card:ℝ) ≤ δ*(r:ℝ)^3 →
        cmi (White.table hν X).H (truth P) (truth Z ∪ Y.read) (truth Q) ≤ ε →
        cmi (White.table hν X).H (truth P) (truth Z ∪ W.read) (truth Y.support) ≤ ε →
        cmi (White.table hν X).H (truth P) (truth Z ∪ U.read) (truth Q) ≤ 2*ε+C*δ^η := by
  obtain ⟨C,η,hC,hη,hTouch⟩ := Scaling.Recovery.Relay.Touch.small_scaled hν hM
  refine ⟨C,η,hC,hη,?_⟩
  intro r hr c P Q Z Y U D W ε δ X H hX hScale hZ hu hd hw huw hud hwd hp hdw hSplit hδ hCard h₁ h₂
  have h₀ := drop_screen (Q := Q) (Z := Z) (White.table hν X) hSplit hp hdw
  have h₃ := hTouch hr hX hScale hZ hw hd hu huw hud hwd hδ hCard
  linarith only [h₀,h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
