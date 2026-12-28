module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Transport.Mono
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume

/-! The first wired harmonic bounds the response on any subvolume.
All comparisons use the temperature of the finite annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open Stress.Fixed.Construction.WallGate
open LayerBridge.Twist
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open Ring.Patch (τ inclusion)

variable {Ω A S T : Finset Site} {β δ : ℝ}

theorem Response.swap (h : Response β Ω S T δ) : Response β Ω T S δ := by
  intro t ht
  rw [Angle.cross_swap]
  exact h t ht

theorem Response.restrict (h : Response β Ω S T δ) (hβ : 0 ≤ β)
    (hd : Disjoint S T) (ha : A ⊆ Ω) {U V : Finset Site} (hu : U ⊆ S) (hv : V ⊆ T) :
    Response β A U V δ := by
  intro t ht
  have hn (D W : Finset Site) : 0 ≤ Angle.supported D W t := fun _ => ite_nonneg ht.le le_rfl
  have he (X Y : Finset Site) (hxy : X ⊆ Y) (x : ↥A) :
      Angle.supported A X t x ≤ Angle.supported Ω Y t (inclusion ha x) := by
    by_cases hx : x.val ∈ X
    · exact le_of_eq ((ite_eq_left hx).trans (ite_eq_left (hxy hx)).symm)
    · rw [Angle.supported,ite_eq_right hx]
      exact hn _ _ _
  refine le_trans ?_ (h t ht)
  refine Angle.cross_mono_embedding (inclusion ha) (inclusion (XY.Current.internal_mono ha))
    (fun _ => rfl) (fun _ => hβ) (fun _ => hβ) (fun _ => le_rfl)
    (hn _ _) (hn _ _) (hn _ _) (hn _ _) ?_ (he _ _ hu) (he _ _ hv)
  intro x
  by_cases hx : x.val ∈ S
  · simp [Angle.supported, Finset.disjoint_left.mp hd hx]
  · simp [Angle.supported, hx]

variable (hβ : 0 ≤ β)

private def density (Ω S T : Finset Site) (β : ℝ) (a : Circle) : ℝ :=
  joint (region Ω S) (region Ω T)
    (graphWeight (Angle.start Ω) (Angle.stop Ω) (fun _ => β)) 1 (fun _ => a)

private theorem harmonic (Ω S T : Finset Site) :
    τ (freeGraph hβ Ω) (region Ω S) (region Ω T) =
      (∫ a, XY.re a * density Ω S T β a ∂XY.uniform) /
        ∫ a, density Ω S T β a ∂XY.uniform := by
  rw [Thin.RootAngle.tau_angular]
  simp only [density, Angle.freeGraph_eq Ω hβ, Thin.RootAngle.profile]
  rfl

theorem response_of_wire (hle : β ≤ betaChi) (hd : Disjoint S T)
    (hw : τ (freeGraph hβ Ω) (region Ω S) (region Ω T) ≤ δ) (hδ : δ ≤ 1 / 8) :
    Response β Ω S T (4*δ) := by
  obtain ⟨C,hC⟩ := Angle.finite_response Ω S T hd
  have hj : 0 ≤ (fun _ : ↥(XY.Current.internalBonds Ω) => β) := fun _ => hβ
  have hu : ∀ t : ℝ, 0 < t → Angle.cross (Angle.start Ω) (Angle.stop Ω)
      (fun _ => β) (Angle.pinField (region Ω S) t) (Angle.pinField (region Ω T) t) ≤ C := by
    intro t ht
    rw [Angle.pinField_region, Angle.pinField_region]
    exact response_of_critical hC hd hβ hle t ht
  obtain ⟨K,_,hp,he⟩ := Hole.pin_profile hj (region_disjoint hd) hu
  have hc : Continuous (density Ω S T β) :=
    (continuous_joint _ _ (continuous_graphWeight _ _ _) 1).comp
      (continuous_pi fun _ => continuous_id)
  have hZ : 0 < ∫ z, density Ω S T β z ∂XY.uniform :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 1) hc
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun z => (hp.positive z).le) (hp.positive 1).ne'
  rw [harmonic] at hw
  intro t ht
  rw [← Angle.pinField_region, ← Angle.pinField_region]
  exact (he t ht).trans (hp.le_of_moment hc hδ ((div_le_iff₀ hZ).mp hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
