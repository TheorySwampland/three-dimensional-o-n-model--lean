module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Position
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Writing the radial labels as template words with a common unit. At
the outer end inversion contributes one weight for each point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Critical (Spacing)
open Stress.Insertion.Radial (inv_radius inv_injective)
open Mobius (sphere)
open Mobius.Table (Inside Outside ofLabel points act monic)
open MvPolynomial

namespace Pattern

/-- The empty product, used to pad one of the lists of words. -/
def blank : Pattern := ⟨0,Fin.elim0,Fin.elim0⟩

def direct {a b : ℝ} (w : Eliminate.Label a b) : Pattern := ⟨w.val.length,w.val.point,w.val.label⟩

def inverted (w : Outside) : Pattern := ⟨w.val.length,inversion ∘ w.val.point,w.val.label⟩

/-- The inverse of the common normalization of a word. -/
def stripUnit (p : Pattern) (Δ : ℝ) (τ : Spacing) : ℝ := ((τ.val^Δ)^p.size)⁻¹

/-- The scale factors in the inversion of an outer word. -/
def reflectFactor (w : Outside) (Δ : ℝ) : ℝ :=
  ∏ i, (sphere 0 1 one_pos).weight (w.val.point i)^Δ

theorem strip (p : Pattern) (Δ : ℝ) (τ : Spacing) :
    p.stripUnit Δ τ • p.product Δ τ = monic p.color p.point := by
  have he : p.product Δ τ = (τ.val^Δ)^p.size • monic p.color p.point := by
    simpa only [product,fieldAt,monic,Finset.card_univ,Fintype.card_fin] using
      (Finset.smul_prod Finset.univ (τ.val^Δ) (fun i => (X (p.color i,p.point i) : Mobius.Table))).symm
  rw [he,stripUnit,inv_smul_smul₀ (pow_pos (Real.rpow_pos_of_pos τ.property Δ) p.size).ne']

theorem monic_label {a b : ℝ} (w : Eliminate.Label a b) :
    monic w.val.label w.val.point = ofLabel w := by
  classical
  have hi : Function.Injective (fun i => (w.val.label i,w.val.point i)) :=
    fun i j he => w.val.distinct (congrArg Prod.snd he)
  rw [ofLabel,Mobius.Table.word,points,Finset.prod_image hi.injOn]
  rfl

theorem direct_product {a b : ℝ} (w : Eliminate.Label a b) (Δ : ℝ) (τ : Spacing) :
    (direct w).stripUnit Δ τ • (direct w).product Δ τ = ofLabel w :=
  ((direct w).strip Δ τ).trans (monic_label w)

theorem inverted_product (w : Outside) (Δ : ℝ) (τ : Spacing) :
    (reflectFactor w Δ * (inverted w).stripUnit Δ τ) • (inverted w).product Δ τ =
      act Δ (sphere 0 1 one_pos) (ofLabel w) := by
  have hm (x : Point 2) : (sphere 0 1 one_pos).map x = inversion x := by
    change (0 : Point 2) + (1:ℝ)^2 • (1 : Stress.Tensor).mulVec (inversion (x - 0)) = _
    rw [zero_add,one_pow,one_smul,Matrix.one_mulVec,sub_zero]
  rw [mul_smul,strip,← monic_label,act,monic,monic,map_prod]
  simp only [Mobius.Table.push_X,hm,← smul_eq_C_mul,Finset.prod_smul]
  rfl

theorem direct_injective {a b : ℝ} (w : Eliminate.Label a b) : Function.Injective (direct w).point := w.val.distinct

theorem inverted_injective (w : Outside) : Function.Injective (inverted w).point :=
  inv_injective.comp w.val.distinct

theorem direct_low_of_bound {a b : ℝ} (hb : b ≤ Mobius.Table.unit/2) (w : Eliminate.Label a b)
    (i : Fin (direct w).size) : radius ((direct w).point i) < 1/2 :=
  (w.property i).2.trans_le (hb.trans (by unfold Mobius.Table.unit; norm_num))

theorem direct_low (w : Inside) (i : Fin (direct w).size) : radius ((direct w).point i) < 1/2 :=
  direct_low_of_bound le_rfl w i

theorem inverted_high (w : Outside) (i : Fin (inverted w).size) :
    2 < radius ((inverted w).point i) ∧ radius ((inverted w).point i) < 4 := by
  change 2 < radius (inversion (w.val.point i)) ∧ radius (inversion (w.val.point i)) < 4
  rw [inv_radius (w.val.nonzero i)]
  have hp := Stress.Geometry.radius_pos (w.val.nonzero i)
  rw [← one_div,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [(w.property i).1,(w.property i).2]

end Pattern

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
