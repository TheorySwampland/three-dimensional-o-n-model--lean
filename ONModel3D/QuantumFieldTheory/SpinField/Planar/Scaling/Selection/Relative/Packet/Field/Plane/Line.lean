module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Normal

/-! Separate the positive half of the triangular sum from all
layers whose support may meet the midplane. At a fixed site the
retained part is a finite sum of finite letter tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (halfTurn)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

variable (x : regular v.fixed) (L : ℕ)

def forward (y : Tangent) :=
  ∑ j ∈ positive L, weight L j • atSite v x j y

def backward (y : Tangent) :=
  ∑ j ∈ negative L, weight L j • atSite v x j y

def retained (y : Tangent) :=
  ∑ j ∈ positive L, weight L j • ∑ n ∈ Finset.range j.toNat, atSite v (piece x n) j y

def loss (y : Tangent) := forward v x L y - retained v x L y
def opposite (y : Tangent) := theta v (loss v x L y)
def error (y : Tangent) := loss v x L y + opposite v x L y

theorem bulk_split (M : ℕ) :
    bulk v x L M = row M (forward v x L) + row M (backward v x L) := by
  have he (y : Tangent) :
      ∑ j ∈ support L, weight L j • atSite v x j y = forward v x L y + backward v x L y :=
    split L (fun j => atSite v x j y)
  unfold bulk row
  rw [← smul_add,← Finset.sum_add_distrib]
  simp only [← he]
  rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_comm,Finset.smul_sum]

variable {x}

theorem theta_forward (hx : x ∈ v.U.Sym v.fixed) (y : Tangent) :
    theta v (forward v x L y) = backward v x L y := by
  unfold forward backward
  rw [mirror L (fun j => atSite v x j y),map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,atSite,theta_shift v hx]; rfl

theorem theta_retained (hx : x ∈ v.U.Sym v.fixed) (M : ℕ) :
    theta v (row M (retained v x L)) =
      row M (backward v x L) - row M (opposite v x L) := by
  have he (y : Tangent) :
      theta v (retained v x L y) = backward v x L y - opposite v x L y := by
    rw [opposite,loss,map_sub,theta_forward v L hx,sub_sub_cancel]
  simp only [row,map_smul,map_sum,he,Finset.sum_sub_distrib,smul_sub]

theorem restored (hx : x ∈ v.U.Sym v.fixed) (M : ℕ) :
    row M (retained v x L) + theta v (row M (retained v x L)) =
      bulk v x L M - row M (error v x L) := by
  rw [theta_retained v L hx,bulk_split]
  have he : row M (error v x L) = row M (forward v x L) -
      row M (retained v x L) + row M (opposite v x L) := by
    simp only [row,error,loss,Finset.sum_add_distrib,Finset.sum_sub_distrib,smul_sub,smul_add]
  rw [he]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
