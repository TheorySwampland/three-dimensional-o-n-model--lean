module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Template coefficients which respect the signed permutations of the
coordinates and of the spin components. They are averages over the group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate

open Critical QFTInfra.Foundation Stress Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Projection (combine)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a b : ℝ}

/-- Move all points of a label by a symmetry. -/
def turned (g : Group3) (w : Label a b) : Label a b := ⟨moved g w.val,fun i => by
  have h : radius ((moved g w.val).point i) = radius (w.val.point i) :=
    (congrArg radius (congrFun (moved_point g w.val) i)).trans (radius_point g.1 _)
  exact ⟨(w.property i).1.trans_eq h.symm,h.trans_lt (w.property i).2⟩⟩

/-- Move a finite list of labels, with the signs of the spin components. -/
def turnList (g : Group3) : (Label a b →₀ ℝ) →ₗ[ℝ] Label a b →₀ ℝ :=
  Finsupp.linearCombination ℝ fun w => factor g.2 w.val.label • Finsupp.single (turned g w) 1

variable (s : Letter.Packet.Field.Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q))

theorem combine_linear (c : Label a b →₀ ℝ) : combine (pointVector Q Δ) c =
    Finsupp.linearCombination ℝ (pointVector Q Δ) c := rfl

theorem combine_turn (g : Group3) (c : Label a b →₀ ℝ) :
    combine (pointVector Q Δ) (turnList g c) = action s ho g (combine (pointVector Q Δ) c) := by
  let L : (Label a b →₀ ℝ) →ₗ[ℝ] space Q Δ :=
    (Finsupp.linearCombination ℝ (pointVector Q Δ)).comp (turnList g)
  let M : (Label a b →₀ ℝ) →ₗ[ℝ] space Q Δ :=
    (action s ho g).toLinearEquiv.toLinearMap.comp (Finsupp.linearCombination ℝ (pointVector Q Δ))
  have h : L = M := by
    refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
    change Finsupp.linearCombination ℝ (pointVector Q Δ) (Finsupp.linearCombination ℝ _
      (Finsupp.single w 1)) = action s ho g (Finsupp.linearCombination ℝ _ (Finsupp.single w 1))
    rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,one_smul,one_smul,
      map_smul,Finsupp.linearCombination_single,one_smul]
    exact (action_vector s ho g w.val).symm
  exact congrArg (fun T : (Label a b →₀ ℝ) →ₗ[ℝ] space Q Δ => T c) h

private theorem mean_apply {G E H : Type*} [Fintype G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (r : ℝ) (A : G → E →L[ℝ] H) (y : E) :
    (r • ∑ g, A g) y = r • ∑ g, A g y := by
  rw [_root_.smul_apply,_root_.sum_apply]

variable {p : ℝ}

/-- The action on the finite band. -/
def bandTurn (g : Group3) : low Q Δ p →L[ℝ] low Q Δ p :=
  ((action s ho g).toContinuousLinearEquiv.toContinuousLinearMap.comp (low Q Δ p).subtypeL).codRestrict
    _ fun x => action_band s ho p g x.val x.property

theorem bandTurn_apply (g : Group3) (x : low Q Δ p) :
    (bandTurn s ho g x : space Q Δ) = action s ho g x.val := rfl

theorem bandTurn_mul (g h : Group3) (x : low Q Δ p) :
    bandTurn s ho (g*h) x = bandTurn s ho g (bandTurn s ho h x) := Subtype.ext (by
  simp only [bandTurn_apply,map_mul]
  rfl)

theorem bandTurn_norm (g : Group3) (x : low Q Δ p) : ‖bandTurn s ho g x‖ = ‖x‖ :=
  (action s ho g).norm_map x.val

variable {κ : Type} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (low Q Δ p))

/-- The average of the coefficients over the group. -/
def averaged (c : κ → Label a b →₀ ℝ) (j : κ) : Label a b →₀ ℝ :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3, ∑ i,
    ⟪e i,bandTurn s ho g⁻¹ (e j)⟫ • turnList g (c i)

/-- One term of the average. -/
def twist (c : κ → Label a b →₀ ℝ) (g h : Group3) : low Q Δ p →L[ℝ] space Q Δ :=
  ((action s ho g).toContinuousLinearEquiv.toContinuousLinearMap.comp (realize e c Q Δ)).comp
    (bandTurn s ho h)

theorem twist_apply (c : κ → Label a b →₀ ℝ) (g h : Group3) (x : low Q Δ p) :
    twist s ho e c g h x = action s ho g (realize e c Q Δ (bandTurn s ho h x)) := rfl

private theorem twist_mean (c : κ → Label a b →₀ ℝ) (r : ℝ) (x : low Q Δ p) :
    (r • ∑ g : Group3, twist s ho e c g g⁻¹) x =
      r • ∑ g : Group3, action s ho g (realize e c Q Δ (bandTurn s ho g⁻¹ x)) := by
  rw [mean_apply]
  exact congrArg (fun y => r • y) (Finset.sum_congr rfl fun g _ => twist_apply s ho e c g g⁻¹ x)

theorem realize_averaged (c : κ → Label a b →₀ ℝ) (x : low Q Δ p) :
    realize e (averaged s ho e c) Q Δ x = (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3,
      action s ho g (realize e c Q Δ (bandTurn s ho g⁻¹ x)) := by
  have hj (j : κ) : combine (pointVector Q Δ) (averaged s ho e c j) =
      (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3,
        action s ho g (realize e c Q Δ (bandTurn s ho g⁻¹ (e j))) := by
    rw [combine_linear,averaged,map_smul,map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_sum,realize_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,← combine_turn s ho,combine_linear]
  let T : low Q Δ p →L[ℝ] space Q Δ :=
    (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3, twist s ho e c g g⁻¹
  have hT (y : low Q Δ p) : T y = (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3,
      action s ho g (realize e c Q Δ (bandTurn s ho g⁻¹ y)) := twist_mean s ho e c _ y
  rw [realize_apply,← hT]
  simp only [hj,← hT]
  nth_rw 2 [← e.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,e.repr_apply_apply]

/-- The averaged synthesis respects the symmetries. -/
theorem realize_turn (c : κ → Label a b →₀ ℝ) (g : Group3) (x : low Q Δ p) :
    action s ho g (realize e (averaged s ho e c) Q Δ x) =
      realize e (averaged s ho e c) Q Δ (bandTurn s ho g x) := by
  rw [realize_averaged,realize_averaged,map_smul,map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  change _ = action s ho (g*h) (realize e c Q Δ (bandTurn s ho (g*h)⁻¹ (bandTurn s ho g x)))
  rw [← bandTurn_mul,mul_inv_rev,inv_mul_cancel_right,map_mul]
  rfl

theorem averaged_project [FiniteDimensional ℝ (low Q Δ p)] {c : κ → Label a b →₀ ℝ}
    (h : (low Q Δ p).orthogonalProjectionOnto.comp (realize e c Q Δ) = 1) :
    (low Q Δ p).orthogonalProjectionOnto.comp (realize e (averaged s ho e c) Q Δ) = 1 := by
  ext x
  change ((low Q Δ p).starProjection (realize e (averaged s ho e c) Q Δ x)) = x.val
  have hx (y : low Q Δ p) : (low Q Δ p).starProjection (realize e c Q Δ y) = y.val :=
    congrArg (fun T : low Q Δ p →L[ℝ] low Q Δ p => (T y : space Q Δ)) h
  rw [realize_averaged,map_smul,map_sum]
  have hg (g : Group3) : (low Q Δ p).starProjection
      (action s ho g (realize e c Q Δ (bandTurn s ho g⁻¹ x))) = x.val := by
    rw [← project_action s ho (action_band s ho p),hx,← bandTurn_apply,← bandTurn_mul,
      mul_inv_cancel,bandTurn_apply,map_one]
    rfl
  rw [Finset.sum_congr rfl fun g _ => hg g,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem averaged_near {c : κ → Label a b →₀ ℝ} {ε : ℝ}
    (h : ‖realize e c Q Δ - (low Q Δ p).subtypeL‖ ≤ ε) :
    ‖realize e (averaged s ho e c) Q Δ - (low Q Δ p).subtypeL‖ ≤ ε := by
  have hε := (ContinuousLinearMap.opNorm_nonneg _).trans h
  have hn : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
  have hx : (realize e (averaged s ho e c) Q Δ - (low Q Δ p).subtypeL) x =
      (Fintype.card Group3:ℝ)⁻¹ • ∑ g : Group3, action s ho g
        ((realize e c Q Δ - (low Q Δ p).subtypeL) (bandTurn s ho g⁻¹ x)) := by
    have hg (g : Group3) : action s ho g
        ((realize e c Q Δ - (low Q Δ p).subtypeL) (bandTurn s ho g⁻¹ x)) =
        action s ho g (realize e c Q Δ (bandTurn s ho g⁻¹ x)) - x.val := by
      rw [_root_.sub_apply,map_sub]
      congr 1
      change action s ho g (bandTurn s ho g⁻¹ x : low Q Δ p).val = _
      rw [← bandTurn_apply,← bandTurn_mul,mul_inv_cancel,bandTurn_apply,map_one]
      rfl
    rw [Finset.sum_congr rfl fun g _ => hg g,Finset.sum_sub_distrib,smul_sub,Finset.sum_const,
      Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn.ne',_root_.sub_apply,
      realize_averaged]
    rfl
  rw [hx,norm_smul,norm_inv,Real.norm_of_nonneg hn.le,inv_mul_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun g _ => ?_).trans_eq
    (Finset.sum_const (ε*‖x‖) |>.trans (by rw [Finset.card_univ,nsmul_eq_mul])))
  rw [LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.le_of_opNorm_le _ h _).trans_eq (by rw [bandTurn_norm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
end
end
