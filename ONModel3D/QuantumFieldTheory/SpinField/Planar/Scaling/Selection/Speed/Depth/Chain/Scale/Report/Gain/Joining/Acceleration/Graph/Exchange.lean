module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Relation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Bridge
import Mathlib.Tactic.Ring

/-! On finite graph inputs, exchanging the template column
and exterior reading for polynomial operations is exact.
The extra mark weight cancels the atom normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Network Network.Flow
open Network.Flow.Mark
open Network.Flow.Slot (ValidLocal)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Point radius)
open Mobius.Table (Kit tree run kids_eq zoom stretch)
open Diagram.Forest (subtree children child_subtree_card_lt)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ A B u : ℝ} {k : Kit κ}
    {F : Frame κ} {w : Flow.Family}

open Network.Flow.Slot (Room Local Mass Placement armLabel)
open Calibration
open Letter.Period.Magnetic.Placement (translate marks_shift)
variable {a γ : ℝ} {η : Wide} {S : Local F u → Prop} {x : Mass F u} {X : Mobius.Table}
    {h : Room F u η γ} {p : Placement F u}

local notation "R" => Related K Δ k a η

open Mobius.Table (act value)
open Joint.Change (exterior exterior_apply)

def listing (K : Kernel 2) (Δ : ℝ) (k : Kit κ) : Mobius.Table →ₗ[ℝ] κ → ℝ where
  toFun T i := Mobius.Table.value K (act Δ (Mobius.sphere 0 1 one_pos) (k.outer i) * T)
  map_add' P Q := by ext i; simp only [mul_add,map_add,Pi.add_apply]
  map_smul' c P := by ext i; simp only [RingHom.id_apply,mul_smul_comm,map_smul,Pi.smul_apply]

def insert (k : Kit κ) : (κ → ℝ) →ₗ[ℝ] Mobius.Table where
  toFun z := ∑ i, z i • k.inner i
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c x := by simp only [RingHom.id_apply,Pi.smul_apply,smul_sum,smul_smul,smul_eq_mul]

theorem related_column (p : Placement F u) (hf : F.Prints Δ k) (hF : Fit F) (z : κ → ℝ) :
    R (fun _ => True) (p.column η z) (insert k z) := by
  rw [p.column_apply]
  change R _ _ (∑ i, z i • k.inner i)
  refine Related.sum _ fun i _ => Related.smul _ ?_
  rw [← hf.inner]
  refine Related.sum _ fun j _ => Related.smul _ ?_
  let y : Local F u := ⟨_,p.localWord j⟩
  have hc : Flow.count y.val.2 = 0 := by
    change Flow.count (F.lowWord j).2 = 0
    rw [Frame.lowWord,Pattern.count_at]
  have he : table K Δ k F y.val = (F.ends.inner j).product Δ F.ends.unit := by
    rw [plain hF y.property.1 (F.lowWord_plain j)]
    exact Pattern.allLegs_unit _ _ _
  rw [← he,← High.atom_unmarked a η y hc]
  exact .atom _ trivial

theorem Related.exchange {o : F.Tables}
    (hx : R S x X) (h : Room F u η γ) (p : Placement F u)
    (hf : F.Prints Δ k) (ha : 0 < a)
    (hv : Steady F.cost F.period_pos o (High.weight a (Flow.reference K Δ k F.protect F.ratio.val))) :
    exterior F h o (F.slice o η.width) x = listing K Δ k X := by
  induction hx with
  | zero => rw [map_zero,map_zero]
  | add _ _ hu hw => rw [map_add,map_add,hu,hw]
  | smul c _ hu => rw [map_smul,map_smul,hu]
  | atom y _ =>
    ext i
    change _ = Mobius.Table.value K
      (act Δ (Mobius.sphere 0 1 one_pos) (k.outer i) * table K Δ k F y.val)
    rw [← hf.outer i,Finset.sum_mul,map_sum,exterior_apply]
    refine sum_congr rfl fun j _ => ?_
    have hc : Flow.count (join (F.topWord j Frame.unit.2) y.val).2 = Flow.count y.val.2 := by
      rw [count_join,Frame.topWord,Pattern.count_at,zero_add]
    rw [High.atom,map_smul,Slot.pairing_point,F.put_slice,hv η,High.weight,hc,
      outside h.fit p h.upper y.property,smul_eq_mul,smul_mul_assoc,map_smul,smul_eq_mul,
      ← mul_assoc,← mul_pow,inv_mul_cancel₀ ha.ne',one_pow,one_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
