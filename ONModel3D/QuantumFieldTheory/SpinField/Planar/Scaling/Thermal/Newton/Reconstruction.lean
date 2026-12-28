module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Scaling

/-! Reconstruct a single joint Wightman multiplet for each field limit
of moving thermal rows. No assumption of a common spin law or a fixed
temperature enters this reconstruction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Critical.Interaction Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.WightmanAxiom
open Newton.Reconstruction

variable {D : ℝ} {P : FieldLaw 2} {b : ℕ → Band} {u : ℕ → ℕ} {M : MomentFamily 2}

theorem Newton.Reconstruction.realize (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun j => row (b j) (u j)) P)
    (hm : RepresentsMoments P M)
    (hj : Joint (fun j => XY.freeState (b j)) (fun j => Decay.Flat.mesh (u j)) M) :
    ∃ W : JointDistribution 2 (Fin 2), Reconstructs P M W := by
  obtain ⟨_,h₀⟩ := hj.exists_separatedDensity
  have hr := hj.mirrors
  have hc := charge hl
  have hw := windowEstimate hu hl
  obtain ⟨_,hd⟩ := h₀.exists_chart hm hr (hc.separated hw)
  have hstep := hd.sorted hm hr (hc.chain hw gridDecayConstant_pos.le)
  have hos := hj.os hm (hj.separated hd hstep)
  let V := Critical.Rotation.points (hr.axis 0) hd hm
  obtain ⟨A⟩ := V.exists_insertion hd hm (hc.chain hw gridDecayConstant_pos.le)
  obtain ⟨T,_⟩ := A.time_estimate hd hm (hc.gap hw gridDecayConstant_pos.le)
  have h1 : ∀ l, M 1 l = 0 := fun l => ContinuousLinearMap.ext fun f =>
    hj.odd odd_one l f
  have hwick := Critical.Reconstruction.Chain.wick T hd hos h1
  exact ⟨_, hm, hos, hwick, Critical.Reconstruction.Chain.multiplet T hd hos h1,
    fun i => Critical.Reconstruction.zero_of_euclidean_zero hwick
      (fun f => hj.odd odd_one (fun _ => i) f.val)⟩

theorem InWindow.reconstructs (h : InWindow D P) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs P M W := by
  obtain ⟨b,u,hu,_,hl⟩ := h
  obtain ⟨M,hm,hj⟩ := exists_joint hu hl
  exact ⟨M,realize hu hl hm hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
