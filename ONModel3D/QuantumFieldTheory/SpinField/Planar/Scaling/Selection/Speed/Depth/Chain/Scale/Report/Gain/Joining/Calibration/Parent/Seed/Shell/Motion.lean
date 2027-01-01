module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell.Space

/-! Both whole translations and signed lattice rotations map the shell onto the corresponding shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell

open Finset Network Acceleration
open Recovery.Letter.Restart.Symmetry (Space site site_add site_box)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {X Y : Finset Site} {x y : Site}

theorem shift (hX : X.Nonempty) (z : Site) :
    (shell X).image (z + ·) = shell (Register.shift z X) := by
  have hY := Register.shift_nonempty z hX
  ext y
  rw [mem_image,mem hY]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨⟨u,hu,i,hi,rfl⟩,ho⟩ := (mem hX).mp hx
    exact ⟨⟨z+u,Register.add_mem.mpr hu,i,hi,add_assoc z u i⟩,mt Register.add_mem.mp ho⟩
  rintro ⟨⟨u,hu,i,hi,rfl⟩,ho⟩
  obtain ⟨x,hx,rfl⟩ := Register.mem_shift.mp hu
  rw [add_assoc] at ho ⊢
  exact ⟨x+i,(mem hX).mpr ⟨⟨x,hx,i,hi,rfl⟩,mt Register.add_mem.mpr ho⟩,rfl⟩

theorem turn (hX : X.Nonempty) (g : Space) :
    (shell X).image (site g) = shell (X.image (site g)) := by
  have hY := hX.image (site g)
  have he (i : Site) : site g i ∈ X.image (site g) ↔ i ∈ X :=
    by
      constructor
      · intro hi
        obtain ⟨j,hj,ht⟩ := mem_image.mp hi
        exact (site g).injective ht ▸ hj
      exact fun hi => mem_image_of_mem _ hi
  ext y
  rw [mem_image,mem hY]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨⟨u,hu,i,hi,rfl⟩,ho⟩ := (mem hX).mp hx
    exact ⟨⟨site g u,mem_image_of_mem _ hu,site g i,(site_box g 1 i).mp hi,
      (site_add g u i).symm⟩,mt (he _).mp ho⟩
  rintro ⟨⟨u,hu,i,hi,rfl⟩,ho⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨k,rfl⟩ := (site g).surjective i
  rw [← site_add] at ho ⊢
  exact ⟨x+k,(mem hX).mpr ⟨⟨x,hx,k,(site_box g 1 k).mpr hi,rfl⟩,mt (he _).mpr ho⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell
end
