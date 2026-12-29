module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint

/-! Uniformly bounded local matrices act on the same space as the
amplitude. The adjoint actions also use the original matrix families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} {I J K : ι → Type*}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (K i)]

abbrev Family (I J K : ι → Type*) := fun i => Space (I i × J i) (K i)

def westSeq (J K : ι → Type*) [∀ i, Fintype (J i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (K i)]
    (X : ∀ i, Matrix (I i) (I i) ℂ) {L : ℝ} (hX : ∀ i, ‖X i‖ ≤ L) :
    Ultra.operators (Family I J K) :=
  ⟨fun i => west (J i) (K i) (X i), L, fun i => (norm_west_le _).trans (hX i)⟩

def eastSeq (I K : ι → Type*) [∀ i, Fintype (I i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (K i)]
    (Y : ∀ i, Matrix (J i) (J i) ℂ) {L : ℝ} (hY : ∀ i, ‖Y i‖ ≤ L) :
    Ultra.operators (Family I J K) :=
  ⟨fun i => east (I i) (K i) (Y i), L, fun i => (norm_east_le _).trans (hY i)⟩

variable {U : Ultrafilter ι} {u : ∀ i, Matrix (I i × J i) (K i) ℂ}
    {x : Ultra.Space U (Family I J K)} {L : ℝ}

theorem Rep.west (h : Rep U u x) (X : ∀ i, Matrix (I i) (I i) ℂ)
    (hX : ∀ i, ‖X i‖ ≤ L) :
    Rep U (fun i => Lift.west (X i) (u i)) (Ultra.operator U (westSeq J K X hX) x) :=
  h.act _ fun _ => west_embed _ _

theorem Rep.east (h : Rep U u x) (Y : ∀ i, Matrix (J i) (J i) ℂ)
    (hY : ∀ i, ‖Y i‖ ≤ L) :
    Rep U (fun i => Lift.east (Y i) (u i)) (Ultra.operator U (eastSeq I K Y hY) x) :=
  h.act _ fun _ => east_embed _ _

theorem Rep.star_west (h : Rep U u x) (X : ∀ i, Matrix (I i) (I i) ℂ)
    (hX : ∀ i, ‖X i‖ ≤ L) :
    Rep U (fun i => Lift.west (star (X i)) (u i))
      (star (Ultra.operator U (westSeq J K X hX)) x) := by
  have hs : ∀ i, ‖star (X i)‖ ≤ L := fun i => (norm_star _).trans_le (hX i)
  rw [← Ultra.operator_adjoint U (A := westSeq J K X hX) (B := westSeq J K (fun i => star (X i)) hs)
    (.of_forall fun i => (Wave.star_west (J := J i) (K := K i) (X i)).symm)]
  exact h.west _ hs

theorem Rep.star_east (h : Rep U u x) (Y : ∀ i, Matrix (J i) (J i) ℂ)
    (hY : ∀ i, ‖Y i‖ ≤ L) :
    Rep U (fun i => Lift.east (star (Y i)) (u i))
      (star (Ultra.operator U (eastSeq I K Y hY)) x) := by
  have hs : ∀ i, ‖star (Y i)‖ ≤ L := fun i => (norm_star _).trans_le (hY i)
  rw [← Ultra.operator_adjoint U (A := eastSeq I K Y hY) (B := eastSeq I K (fun i => star (Y i)) hs)
    (.of_forall fun i => (Wave.star_east (I := I i) (K := K i) (Y i)).symm)]
  exact h.east _ hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
