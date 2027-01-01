module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Add
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Covariant

/-! Pair the total menu column and the actual restored private letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed

open Network Network.Flow Acceleration
open Turn (Paired)
open Support (Space)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Carrier.Spin (carryWord)
open UniqueCFT.Report (Law)
open Precision.Seed (column)
open Precision.Lift (replace push)
open scoped Classical

variable {κ A V : Type} [Fintype A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {u r : ℝ} {θ : Wide} {g : Group3} {m : ℕ}
    {β : Group3 →* Equiv.Perm A} {K : Word A m → Law A} {p : Law A}
    {Q : Word A m → Space F u r {0}} {v : V}
    {f : Word A m → V →L[ℝ] ℝ} {J : V →L[ℝ] Space F u r {0}}

theorem subtract {x y x' y' : Space F u r {0}}
    (h : Paired θ g x y) (h' : Paired θ g x' y') :
    Paired θ g (x-x') (y-y') := by
  intro T R ht hr he
  rw [map_sub,map_sub,h _ _ ht hr he,h' _ _ ht hr he]

theorem sum {I : Type} [Fintype I] (e : Equiv.Perm I)
    {x : I → Space F u r {0}} (h : ∀ i, Paired θ g (x i) (x (e i))) :
    Paired θ g (∑ i, x i) (∑ i, x i) := by
  intro T R ht hr he
  rw [map_sum,map_sum]
  exact Fintype.sum_equiv e _ _ fun i => h i T R ht hr he

theorem paired (hk : ∀ w a, (K (carryWord β g m w)).mass (β g a) = (K w).mass a)
    (hp : ∀ a, p.mass (β g a) = p.mass a)
    (hq : ∀ w, Paired θ g (Q w) (Q (carryWord β g m w)))
    (hf : ∀ w, f (carryWord β g m w) v = f w v)
    (hj : Paired θ g (J v) (J v)) (a : A) :
    Paired θ g (column K p Q f J a v) (column K p Q f J (β g a) v) := by
  let X (i : A) := ∑ w, (K w).mass i • (f w v • Q w)
  have hx (i : A) : Paired θ g (X i) (X (β g i)) := by
    intro T R ht hr he
    unfold X
    rw [map_sum,map_sum]
    refine Fintype.sum_equiv (carryWord β g m) _ _ (fun w => ?_)
    rw [hk,hf,map_smul,map_smul,map_smul,map_smul,hq w _ _ ht hr he]
  have hh := sum (β g) (x := X) hx
  simp only [column,replace,Precision.Activity.residue,push,_root_.add_apply,_root_.sub_apply,
    _root_.smul_apply,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,hp]
  exact (subtract (hx a) (hh.smul _)).add (hj.smul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
