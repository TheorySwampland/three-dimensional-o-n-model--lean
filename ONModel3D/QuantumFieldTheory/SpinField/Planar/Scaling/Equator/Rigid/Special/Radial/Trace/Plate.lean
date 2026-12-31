module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Profile

/-! For a smooth local operator the commutator is conserved and
zero at the edge of the plate. Consequently the time profile can
be replaced by evaluation at time zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}

open MeasureTheory
variable [CompleteSpace H]
variable (g : Germ R p (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v))
    (hc : Clock (time R) p)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    {z v : H}

variable {N : VonNeumannAlgebra H} {X : H →L[ℂ] H}
local notation "Φ" => g.heated hR hT

variable {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {q r : ℝ}

include hR hT hc hsym in
theorem plate (hd : g.Conserved hR hT) (hg : g.Local net) (hreal : g.Real)
    (hO : Regions R net Ω A B)
    (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R)) (hX : X ∈ smooth (time R) (A r))
    (hr : 0 < r) (hq : r ≤ q) :
    (∫ y, plateAt q y • jump g z X v 0 y) =
      ⟪z,(Φ).field hc (window q (hr.trans_le hq)) ⟨X v,smooth_orbit hX hv⟩ -
        X ((Φ).field hc (window q (hr.trans_le hq)) ⟨v,hv⟩)⟫_ℂ := by
  obtain ⟨K,_,hb⟩ := Passage.profile_bound (hr.trans_le hq)
    (C := fun _ => 0) (fun _ => le_rfl) 0
  have hf : Passage.Far (fun _ => 0) q 0 (current g z X v) := by
    intro k x h₁ h₂
    rw [far g hR hT hc hsym hg hreal hO hz hv hX hr hq k x h₁ h₂,norm_zero,zero_mul]
  have he := hb _ (continuous_current g hR hT hc hsym hz hv hX)
    (conserved g hR hT hc hsym hd hz hv hX) _ le_rfl hf
  rw [ite_eq_left rfl,mul_zero,norm_le_zero_iff,sub_eq_zero,Passage.profile,
    tested g hR hT hc hsym hz hv hX,ContinuousLinearMap.adjoint_inner_left,← inner_sub_right] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
