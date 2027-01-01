module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Home
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Trial

/-! The same finite-Register.support covariance gives the spatial condition
and site independence for the canonical one-letter inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine

open Finset Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Symmetry
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u r δ γ : ℝ} {η : Wide}
    {β : Group3 →* Equiv.Perm A} {g : Group3} {i z : Site} {X Y : Finset Site}

def Compatible (β : Group3 →* Equiv.Perm A) (g : Group3) (z : Site)
    (c : ↥X → A) (d : ↥Y → A) :=
  ∀ x y, (y : ↥Y).val = travel g z (x : ↥X).val → d y = β g (c x)

def Uniform (β : Group3 →* Equiv.Perm A) (η : Wide) (d : Entries A F u r) :=
  ∀ (g : Group3) (z : Site) (X Y : Finset Site), X.image (travel g z) = Y →
    ∀ c c', Compatible β g z c c' →
      Twin η g (r • embed z) (d X c) (d Y c')

variable {d : Entries A F u r}

theorem Uniform.by_site (hd : Uniform β η d) (g : Group3) (z i : Site) (a : A) :
    Turn.Same η (Cube.push g (Parent.cell d i a)) (Parent.cell d (travel g z i) (β g a)) :=
  home (hd g z {i} {travel g z i} (image_singleton ..) _ _ (fun _ _ _ => rfl))

theorem Uniform.strong (hd : Uniform β η d) (i : Site) :
    Spatial.Strong β η (cell d i) := by
  intro g a
  have hh := hd.by_site g⁻¹ (i - site (g⁻¹).1 i) i (β g a)
  rw [travel_apply,sub_add_cancel,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply] at hh
  exact hh

theorem Uniform.same (hd : Uniform β η d) (i j : Site) (a : A) :
    Turn.Same η (cell d i a) (cell d j a) := by
  have hh := hd.by_site 1 (j - site (1:Group3).1 i) i a
  rw [travel_apply,sub_add_cancel,map_one,Equiv.Perm.one_apply,Cube.push_one] at hh
  exact hh

theorem Uniform.flat {d : Entries A F (r*(1/2+δ)) r}
    (hd : Uniform β η d) (l : Length F u r δ) (h : Slot.Room F u η γ) (i j : Site) (a : A) :
    normalize l h (cell d i a) = normalize l h (cell d j a) := by
  have hh := normalized l h 1 (x := cell d i a) (y := cell d j a) (by
    rw [Cube.action,inv_one,Cube.push_one]
    exact hd.same i j a)
  rwa [Cube.action,inv_one,Cube.push_one] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
