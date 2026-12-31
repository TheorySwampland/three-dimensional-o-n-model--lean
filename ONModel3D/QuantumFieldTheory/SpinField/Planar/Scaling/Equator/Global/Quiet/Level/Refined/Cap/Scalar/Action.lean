module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Motion

/-! The three motions making a disk chart preserve the common
set of compact scalar waves and intertwine their spin reflections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Critical.Interaction Real Set MeasureTheory
open Planar.Recovery.Plane (space)
open Level.Even.Sign (antipode)
open Disk (shiftKeeps scale_keeps lawCircle)
open UniqueCFT.Geometry.Wedge (Motion)

variable {Q : FieldLaw 2} {c Δ s : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ω : H} {U V : Motion H} {j : space Q →ₗᵢ[ℂ] H}

theorem Test.undo (a : Test Q c) (hd : Scales Q Δ) (hs : 0 < s) :
    (a.resize hd (inv_pos.mpr hs)).resize hd hs = a := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  change Disk.stretch Δ hs (Disk.stretch Δ (inv_pos.mpr hs) a.f) x = _
  rw [Disk.stretch_apply,Disk.stretch_apply,inv_smul_smul₀ hs.ne',Real.inv_rpow hs.le,
    inv_inv,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hs _).ne']

variable (k : Keeps Q antipode) (hu : ∀ z, U (j z) = j (k.act z)) (hv : V Ω = Ω)

include hu hv

theorem action (F : Test Q c → Test Q c)
    (hs : ∀ b : Test Q c, ∃ a, (F a).wave = b.wave)
    (h₁ : ∀ a : Test Q c, V (j a.wave) = j (F a).wave)
    (h₂ : ∀ a : Test Q c, V (j (k.act a.wave)) = j (k.act (F a).wave)) :
    Acts (generators j c) Ω U V := by
  refine ⟨hv,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨F a,(h₁ a).symm⟩
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := hs b
    exact ⟨_,⟨a,rfl⟩,(h₁ a).trans (congrArg j ha)⟩
  rintro _ ⟨a,rfl⟩
  rw [h₁,hu,hu,h₂]

theorem pull (L : space Q →ₗᵢ[ℂ] space Q)
    (hV : ∀ z, V (j (L z)) = j z)
    (F : Test Q c → Test Q c) (hs : ∀ b : Test Q c, ∃ a, (F a).wave = b.wave)
    (h₁ : ∀ a : Test Q c, (F a).wave = L a.wave)
    (h₂ : ∀ a : Test Q c, k.act (F a).wave = L (k.act a.wave)) :
    Acts (generators j c) Ω U V := by
  have ht : V⁻¹ Ω = Ω := V.symm_apply_eq.mpr hv.symm
  rw [← inv_inv V]
  refine (action k hu ht F hs ?_ ?_).inverse
  · intro a
    rw [h₁]
    exact V.symm_apply_eq.mpr (hV _).symm
  intro a
  rw [h₂]
  exact V.symm_apply_eq.mpr (hV _).symm

theorem translation (c : ℝ) (hc : Stress.ConformalLaw Q Δ) (w : ℂ)
    (hV : ∀ z, V (j z) = j ((shiftKeeps hc w).act z)) :
    Acts (generators j c) Ω U V := by
  refine pull k hu hv (shiftKeeps hc w).symm.act
    (fun z => by rw [hV,Keeps.act_symm]) (fun a => a.offset hc w)
    (fun b => ⟨b.offset hc (-w),?_⟩) (fun a => a.offset_wave hc w)
    (fun a => a.reverse_offset k hc w)
  simpa using b.twice hc (-w)

theorem dilation (c : ℝ) (hd : Scales Q Δ) (hs : 0 < s)
    (hV : ∀ z, V (j z) = j ((scale_keeps hd hs).act z)) :
    Acts (generators j c) Ω U V := by
  refine pull k hu hv (scale_keeps hd hs).symm.act
    (fun z => by rw [hV,Keeps.act_symm]) (fun a => a.resize hd hs)
    (fun b => ⟨b.resize hd (inv_pos.mpr hs),?_⟩) (fun a => a.resize_wave hd hs)
    (fun a => a.reverse_resize k hd hs)
  rw [Test.undo]

theorem inversion (d : Law Q c Δ) (w : ℂ) (hs : 0 < s)
    (hV : ∀ z, V (j z) = j (lawCircle d.scales d.conformal d.plane w hs z)) :
    Acts (generators j c) Ω U V := by
  refine action k hu hv (fun a => a.circle d w hs) (fun b => ⟨b.circle d w hs,?_⟩)
    (fun a => (hV _).trans (congrArg j (a.circle_wave d w hs)))
    (fun a => (hV _).trans (congrArg j (a.reverse_circle k d w hs)))
  rw [← Test.circle_wave,Test.circle_twice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
