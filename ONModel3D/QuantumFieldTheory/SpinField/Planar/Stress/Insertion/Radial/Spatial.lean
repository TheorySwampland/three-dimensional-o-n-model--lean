module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Flow

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Orthogonal covariance of magnetic point states on the completed
Hilbert space. The time reflection used in the construction is not
distinguished by the spherical pairing. -/

open Matrix

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

variable {Q : Tensor} {n : ℕ} {x : Config 2 n}

theorem Good.spatial (hx : Good x) (hQ : Q.transpose * Q = 1) :
    Good (Q.mulVec ∘ x) := by
  have he (p : Point 2) : Q.transpose.mulVec (Q.mulVec p) = p := by
    rw [mulVec_mulVec,hQ,one_mulVec]
  have hi : Function.Injective Q.mulVec := (show Function.LeftInverse Q.transpose.mulVec
    Q.mulVec from he).injective
  refine ⟨hi.comp hx.1,fun k => ?_,fun k => ?_⟩
  · exact fun h => hx.2.1 k (hi (h.trans (mulVec_zero Q).symm))
  rw [Function.comp_apply,radius_mulVec hQ]
  exact hx.2.2 k

theorem inv_spatial (hQ : Q.transpose * Q = 1) (v : Point 2) :
    inversion (Q.mulVec v) = Q.mulVec (inversion v) := by
  rw [inversion,inversion,radius_mulVec hQ,mulVec_smul]

def shifted (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (Q : Tensor)
    (x : Word) : Space G Δ := state G Δ x.label (Q.mulVec ∘ x.point)

theorem shifted_inner (hc : G.IsConformal (fun _ => Δ)) (hQ : Q.transpose * Q = 1)
    (a b : Word) :
    ⟪shifted G Δ Q a,shifted G Δ Q b⟫_ℝ = ⟪vector G Δ a,vector G Δ b⟫_ℝ := by

  have he := (conformal_spin hc _ (Fin.append a.label b.label) _ (a.joint_distinct b)).1
    Q 0 1 hQ one_pos
  simp only [one_smul,add_zero,Real.one_rpow,one_mul] at he
  have hx : (fun i => Q.mulVec (Fin.append a.outer b.point i)) =
      Fin.append (inversion ∘ (Q.mulVec ∘ a.point)) (Q.mulVec ∘ b.point) := by
    rw [show (fun i => Q.mulVec (Fin.append a.outer b.point i)) =
      Q.mulVec ∘ Fin.append a.outer b.point from rfl,map_append]
    have hm : Q.mulVec ∘ a.outer = inversion ∘ (Q.mulVec ∘ a.point) :=
      funext fun k => (inv_spatial hQ (a.point k)).symm
    rw [hm]
  rw [hx] at he
  rw [shifted,shifted,inner_state hc a.label (a.good.spatial hQ) b.label (b.good.spatial hQ),
    inner_vector hc]
  change (size Δ (Q.mulVec ∘ a.point))⁻¹ * spin G (a.length+b.length)
    (Fin.append a.label b.label) (Fin.append (inversion ∘ (Q.mulVec ∘ a.point))
      (Q.mulVec ∘ b.point)) = (size Δ a.point)⁻¹ *
        spin G _ (Fin.append a.label b.label) (Fin.append a.outer b.point)
  refine congrArg₂ (· * ·) ?_ he
  simp only [size,Function.comp_apply,radius_mulVec hQ]

theorem shifted_lin_inner (hc : G.IsConformal (fun _ => Δ)) (hQ : Q.transpose * Q = 1)
    (p q : Raw) :
    ⟪lin (shifted G Δ Q) p,lin (shifted G Δ Q) q⟫_ℝ =
      ⟪lift G Δ p,lift G Δ q⟫_ℝ := by
  simp only [← lin_vector,lin_combine,inner_combine,shifted_inner hc hQ]

theorem shifted_controlled (hc : G.IsConformal (fun _ => Δ)) (hQ : Q.transpose * Q = 1) :
    Controlled G Δ (lin (shifted G Δ Q)) := by
  refine ⟨1,fun p => ?_⟩
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, shifted_lin_inner hc hQ]

def spatial (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (Q : Tensor) :
    Space G Δ →L[ℝ] Space G Δ := extend (lin (shifted G Δ Q))

theorem spatial_lift (hc : G.IsConformal (fun _ => Δ)) (hQ : Q.transpose * Q = 1)
    (p : Raw) :
    spatial G Δ Q (lift G Δ p) = lin (shifted G Δ Q) p :=
  (shifted_controlled hc hQ).eq p

theorem spatial_vector (hc : G.IsConformal (fun _ => Δ)) (hQ : Q.transpose * Q = 1)
    (a : Word) : spatial G Δ Q (vector G Δ a) = shifted G Δ Q a :=
  (spatial_lift hc hQ (raw a)).trans (lin_raw _ _)

theorem spatial_state (hc : G.IsConformal (fun _ => Δ)) (hQ : Q.transpose * Q = 1)
    (l : Fin n → Fin 2) (hx : Good x) :
    spatial G Δ Q (state G Δ l x) = state G Δ l (Q.mulVec ∘ x) := by
  rw [state,dite_eq_left hx]
  exact spatial_vector hc hQ (hx.word l)

theorem spatial_inner (hc : G.IsConformal (fun _ => Δ)) (hQ : Q.transpose * Q = 1)
    (u v : Space G Δ) : ⟪spatial G Δ Q u,spatial G Δ Q v⟫_ℝ = ⟪u,v⟫_ℝ := by
  refine (dense_lift G Δ).induction_on
    (p := fun z => ⟪spatial G Δ Q z,spatial G Δ Q v⟫_ℝ = ⟪z,v⟫_ℝ)
    u (isClosed_eq (by fun_prop) (by fun_prop)) (fun p => ?_)
  refine (dense_lift G Δ).induction_on
    (p := fun z => ⟪spatial G Δ Q (lift G Δ p),spatial G Δ Q z⟫_ℝ = ⟪lift G Δ p,z⟫_ℝ)
    v (isClosed_eq (by fun_prop) (by fun_prop)) (fun q => ?_)
  rw [spatial_lift hc hQ,spatial_lift hc hQ,shifted_lin_inner hc hQ]

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
