module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Cayley
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Diamond

/-! # Producing a bounded cross from two jointly continuous slices -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond

open Set Complex Filter
open scoped Topology

open Critical.Rotation (rightPlane)
variable {z w : ℂ} {ε : ℝ}

def branch (ε : ℝ) (z : ℂ) : ℂ := angle (shift ε z)

def read (ε x : ℝ) : ℝ := (branch ε ((|x|:ℝ):ℂ)).re

def trace (ε : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  f (read ε x) (read ε y)

def support (ε : ℝ) : Set ℂ := angle '' cap ε

theorem branch_support (he : 0 < ε) (he' : ε < 1) (hz : 0 ≤ z.re) :
    branch ε z ∈ support ε := ⟨_,shift_mem he he' hz,rfl⟩

theorem support_compact (he : 0 < ε) : IsCompact (support ε) :=
  (cap_compact _).image_of_continuousOn fun _ hz =>
    (angle_diff (cap_subset he hz)).continuousAt.continuousWithinAt

theorem support_subset (he : 0 < ε) : support ε ⊆ slit := by
  rintro _ ⟨z,hz,rfl⟩
  exact angle_mem (cap_subset he hz)

theorem branch_diff (he : 0 < ε) (he' : ε < 1) (hz : 0 ≤ z.re) :
    DifferentiableAt ℂ (branch ε) z :=
  (angle_diff (cap_subset he (shift_mem he he' hz))).comp z (shift_diff (shift_ne he hz))

theorem branch_real (he : 0 < ε) (he' : ε < 1) {x : ℝ} (hx : 0 ≤ x) :
    ((branch ε x).re : ℂ) = branch ε x := by
  have hu : 0 < (shift ε x).re := cap_subset he (shift_mem (z := x) he he' hx)
  have hh := angle_real hu
  rw [shift_real] at hh
  exact hh

theorem read_continuous (he : 0 < ε) (he' : ε < 1) : Continuous (read ε) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hx : ContinuousAt (fun y : ℝ => ((|y| : ℝ) : ℂ)) x :=
    (continuous_ofReal.comp continuous_abs).continuousAt
  have hh := (branch_diff he he' (z := ((|x|:ℝ):ℂ)) (abs_nonneg x)).continuousAt.comp'
    (f := fun y : ℝ => ((|y|:ℝ):ℂ)) (x := x) hx
  exact continuous_re.continuousAt.comp hh

theorem read_real (he : 0 < ε) (he' : ε < 1) {x : ℝ} (hx : 0 < x) :
    (read ε x : ℂ) = branch ε x := by
  rw [read,abs_of_pos hx,branch_real he he' hx.le]

variable {f : ℝ → ℝ → ℂ}

theorem Slice.compressed (hf : Slice f) (he : 0 < ε) (he' : ε < 1) :
    Nonempty (Critical.Rotation.Slice rightPlane (trace ε f)) := by
  obtain ⟨F,hF,hd,ht⟩ := hf
  have hK := (support_compact he).prod ((support_compact he).image continuous_re)
  have hsub : support ε ×ˢ (Complex.re '' support ε) ⊆ slit ×ˢ Set.univ :=
    fun _ h => ⟨support_subset he h.1, Set.mem_univ _⟩
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hF.mono hsub)
  have hb (z : ℂ) (hz : z ∈ rightPlane) : branch ε z ∈ support ε :=
    branch_support he he' (show 0 < z.re from hz).le
  have hu : ContinuousOn (branch ε) rightPlane := fun z hz =>
    (branch_diff he he' (show 0 < z.re from hz).le).continuousAt.continuousWithinAt
  refine ⟨⟨fun z y => F (branch ε z) (read ε y), |B|, abs_nonneg B,?_,?_,?_,?_⟩⟩
  · let g := fun p : ℂ × ℝ => (branch ε p.1,read ε p.2)
    have hg : ContinuousOn g (rightPlane ×ˢ Set.univ) :=
      (hu.comp' (s := rightPlane ×ˢ (Set.univ : Set ℝ)) continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
        ((read_continuous he he').comp continuous_snd).continuousOn
    exact hF.comp hg (fun p hp => ⟨support_subset he (hb _ hp.1),mem_univ _⟩)
  · intro y
    exact (hd (read ε y)).comp (f := branch ε)
      (fun z hz => (branch_diff he he' (show 0 < z.re from hz).le).differentiableWithinAt)
      (fun z hz => support_subset he (hb z hz))
  · intro z hz y
    exact (hB (branch ε z,read ε y)
      ⟨hb z hz,_,branch_support he he' (z := ((|y|:ℝ):ℂ)) (abs_nonneg y),rfl⟩).trans (le_abs_self B)
  · intro x hx y
    have hx' := read_real he he' (show 0 < x from hx)
    have hm : (read ε x : ℂ) ∈ slit := by
      rw [hx']
      exact support_subset he (hb _ hx)
    exact (congrArg (fun u => F u (read ε y)) hx'.symm).trans (ht _ hm _)

theorem compressed_cross (hf : Slice f) (hg : Slice (Function.swap f))
    (he : 0 < ε) (he' : ε < 1) :
    Critical.Rotation.Cross rightPlane (trace ε f) :=
  ⟨hf.compressed he he',hg.compressed he he'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond
end
