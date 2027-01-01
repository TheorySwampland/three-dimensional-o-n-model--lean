module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked.Activity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Paid

/-! Joint affine covariance of the literal starting activity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed

open Network Network.Flow Acceleration
open Support (Space)
open Turn (Paired)
open Acceleration.Bundle (Sheet)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Precision.Seed (Bare Rows along along_apply augmented correct_apply offset allowance)
open Precision.Count (Connected)
open scoped Classical

variable {κ A V : Type} {F : Frame κ} {u r δ H B : ℝ} {η θ : Wide}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : Group3 →* Equiv.Perm A}
    {J : A → V →L[ℝ] Space F (r/2) r {0}}
    {U W : A → Space F (r/2) r {0}}
    {v : Sheet Site V} {t : ℝ}
    (hv : ∀ x, v x = v 0)
    (hj : ∀ g a, Paired θ g (J a (v 0)) (J (β g a) (v 0)))
    (hu : ∀ g a, Paired θ g (U a) (U (β g a)))
    (hw : ∀ g a, Paired θ g (W a) (W (β g a)))

variable [Fintype A] {K C L K₁ K₂ α : ℝ}
    {I : Bare.Rooted F (r*(1/2+δ)) r H η θ B}
    {S : Start.Source F (r*(1/2+δ)) r θ (Sheet Site V)}
local notation "B₀" => Bare.Rooted.ceiling θ B C L

include hv hj hu hw in
theorem initial (hI : Turn.Seed.Invariant I)
    (hb : allowance θ (K₁+K₂) ≤ B₀) (hr : Rows S (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hs : Precision.Seed.Small A (Start.factor B₀ (θ.val-η.val)) (max 1 K) α t) (hn : ‖v‖ ≤ K*‖t‖) :
    Affine.Uniform β η (Precision.Circuit.seed (I.entries C L S J U W t v)) := by
  intro g z X Y e c c' hcc
  have hc : Connected H Y ↔ Connected H X := by
    rw [← e,Affine.connected]
  by_cases hX : Connected H X
  · let Z := X.image (site g.1)
    have hZ : Connected H Z := (Turn.Draw.connected_iff g H X).mpr hX
    let f := Affine.along (f := site g.1) (X := X) (Y := Z) rfl
    let d : ↥Z → A := Equiv.arrowCongr f (β g) c
    have hd (i : ↥X) (j : ↥Z) (hj : j.val = site g.1 i.val) : d j = β g (c i) := by
      have he : f i = j := Subtype.ext hj.symm
      rw [← he]
      exact congrArg (fun k => β g (c k)) (f.symm_apply_apply i)
    have he : Register.shift z Z = Y := (Affine.decompose g z X).symm.trans e
    rw [Precision.Circuit.seed_entry _ hX,Precision.Circuit.seed_entry _ (hc.mpr hX),
      I.entries_slide C L S J U W t v hv he hZ (hc.mpr hX) d c' (by
        intro j k hk
        obtain ⟨i,rfl⟩ := f.surjective j
        exact (hcc i k hk).trans (hd i (f i) rfl).symm)]
    refine Affine.slide ?_ he
    exact Turn.Marked.activity_turn S (along J) (fun _ => U) v rfl hd (fun _ => W)
      (D := I.paid C L X hX) (E := I.paid C L Z hZ) (hI g X Z rfl hX hZ)
      hX.1 hb hr hs hn (adjusted hv hj hu hw g) (fun _ => hw g)
  rw [Precision.Circuit.seed,Precision.Circuit.seed,dite_eq_right hX,dite_eq_right (mt hc.mp hX)]
  exact Affine.zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
