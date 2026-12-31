module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Atom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-! Split a measured arm along one of the added circles.
The second charge includes the first piece in its condition.
This is an identity of extended nonnegative charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece

open Set Metric Clearance
open scoped Topology Classical

variable {s R : ℝ} {i j : ℂ × ℝ} {K J L : Finset (ℂ × ℝ)} {n m : ℕ}
    {P : Finset ℂ} {p z : ℂ} {N S T : Set ℂ}

open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

def charge (M : Set ℂ → VonNeumannAlgebra H) (x : H) (N S T : Set ℂ) :=
  chargeAt x (M N) (join (M N) (M T)) (M S)

structure Row (L : Finset (ℂ × ℝ)) (p : ℂ) (s : ℝ) (N S T : Set ℂ) : Prop where
  open₀ : IsOpen N
  open₁ : IsOpen S
  open₂ : IsOpen T
  bounded₀ : Bornology.IsBounded N
  bounded₁ : Bornology.IsBounded S
  bounded₂ : Bornology.IsBounded T
  disjoint₁ : Disjoint N S
  disjoint₂ : Disjoint N T
  edge₀ : Edge L N
  edge₁ : Edge L S
  near : ∀ z ∈ S, dist z p ≤ 40*s
  far : ∀ z ∈ S, ∀ w ∈ T, 3*s/8 ≤ dist z w

theorem Row.disjoint (h : Row L p s N S T) (hs : 0 < s) : Disjoint S T := by
  refine disjoint_left.mpr fun z hz ht => ?_
  have hh := h.far z hz z ht
  rw [dist_self] at hh
  linarith only [hh,hs]

theorem Row.first (h : Row L p s N S T) (hi : i ∈ L) :
    Row L p s N (S ∩ ball i.1 i.2) T :=
  ⟨h.open₀,h.open₁.inter isOpen_ball,h.open₂,h.bounded₀,h.bounded₁.subset inter_subset_left,
    h.bounded₂,h.disjoint₁.mono_right inter_subset_left,h.disjoint₂,h.edge₀,h.edge₁.inter (edge hi),
    fun _ hz => h.near _ hz.1,fun _ hz => h.far _ hz.1⟩

theorem Row.next (h : Row L p s N S T) (hs : 0 < s) (hi : i ∈ L) :
    Row L p s (N ∪ (S ∩ ball i.1 i.2)) (S \ closure (ball i.1 i.2)) T := by
  have k := h.first hi
  refine ⟨h.open₀.union k.open₁,h.open₁.sdiff isClosed_closure,h.open₂,h.bounded₀.union k.bounded₁,
    h.bounded₁.subset sdiff_subset,h.bounded₂,disjoint_union_left.mpr
      ⟨h.disjoint₁.mono_right sdiff_subset,?_⟩,disjoint_union_left.mpr ⟨h.disjoint₂,k.disjoint hs⟩,
    h.edge₀.union k.edge₁,h.edge₁.inter (edge hi).outside,fun _ hz => h.near _ hz.1,
    fun _ hz => h.far _ hz.1⟩
  exact disjoint_left.mpr fun _ hz ht => ht.2 (subset_closure hz.2)

theorem union (w : Seamless M) (h : IsOpen N) (k : IsOpen S) (hn : Bornology.IsBounded N)
    (hs : Bornology.IsBounded S) : M (N ∪ S) = join (M N) (M S) :=
  le_antisymm (w.union_le h k hn hs)
    (join_le.mpr ⟨w.planar.isotone subset_union_left,w.planar.isotone subset_union_right⟩)

theorem Row.empty (h : Row L p s N ∅ T) (w : Seamless M) (hx : ‖x‖ = 1) :
    charge M x N ∅ T = 0 := by
  have he : join (M N) (M ∅) = M N := by
    rw [← union w h.open₀ h.open₁ h.bounded₀ h.bounded₁,union_empty]
  rw [charge,(w.planar.matrix _ h.open₀ h.bounded₀).symmetry hx
    (w.planar.matrix _ h.open₂ h.bounded₂) (w.planar.matrix _ h.open₁ h.bounded₁)
    (w.planar.locality h.disjoint₂) (w.planar.locality h.disjoint₁)
    (w.planar.locality (show Disjoint T (∅ : Set ℂ) by simp)),he]
  exact le_antisymm (chargeAt_le fun _ _ _ => by simp [change]) bot_le

variable [TopologicalSpace.SeparableSpace H]

theorem Row.split (h : Row L p s N S T) (w : Seamless M) (hx : ‖x‖ = 1)
    (hs : 0 < s) (hi : i ∈ L) (hr : 0 < i.2) :
    charge M x N S T = charge M x N (S ∩ ball i.1 i.2) T +
      charge M x (N ∪ (S ∩ ball i.1 i.2)) (S \ closure (ball i.1 i.2)) T := by
  have k := h.first hi
  have l := h.next hs hi
  have he : M S = join (M (S ∩ ball i.1 i.2)) (M (S \ closure (ball i.1 i.2))) := by
    rw [← union w k.open₁ l.open₁ k.bounded₁ l.bounded₁]
    refine ((Cell.disk w i.1 hr).remove h.open₁ h.bounded₁).trans (congrArg M ?_)
    rw [frontier, (show IsOpen (ball i.1 i.2) from isOpen_ball).interior_eq]
    exact Set.ext fun _ => by simp only [mem_sdiff,mem_union,mem_inter_iff]; tauto
  obtain ⟨hn,hk⟩ := disjoint_union_left.mp l.disjoint₁
  rw [charge,charge,charge,he,union w h.open₀ k.open₁ h.bounded₀ k.bounded₁]
  exact (w.planar.matrix _ h.open₀ h.bounded₀).arm_split hx (w.planar.matrix _ h.open₂ h.bounded₂)
    (w.planar.matrix _ k.open₁ k.bounded₁) (w.planar.matrix _ l.open₁ l.bounded₁)
    (w.planar.locality h.disjoint₂) (w.planar.locality k.disjoint₁) (w.planar.locality hn)
    (w.planar.locality (k.disjoint hs).symm) (w.planar.locality (l.disjoint hs).symm)
    (w.planar.locality hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece
