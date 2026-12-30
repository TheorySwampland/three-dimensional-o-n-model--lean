module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Radius
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm.Rigid
import UniqueCFT.Conformal.Modular.Table.Translation
import UniqueCFT.Entropy.Pulse.Net

/-! Reflection of open plane regions in a circle of any centre and radius.
A similarity transports the action of the unit disk to all the circles used
in a stereographic chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Metric Set
open Rigid.Special.Axis.Dilation (Space Speed)
open Rigid.Special.Axis.MagneticNet.Disk (shift_develop_image)
open Thermal.Dose.Transport.Physical (disk disk_standard scaling inversion mirror_transport)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate conjugate_mul mem_conjugate)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation translate_eq)

/-- Inversion with centre w and radius s, fixing the centre by convention. -/
def circle (w : ℂ) (s : ℝ) (z : ℂ) : ℂ := w + s ^ 2 • Corner.flip (z - w)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}

/-- The action on the plane of the polar conjugations of all disks. -/
def Circles (G : Ground H) : Prop :=
  ∀ w : ℂ, ∀ s : ℝ, 0 < s → ∃ h : StandardAt (planeNet G.net (ball w s)) G.vacuum,
    ∀ A : Set ℂ, IsOpen A → w ∉ A →
      (mirror h).image (planeNet G.net A) = planeNet G.net (circle w s '' A)

/-- Transport the action of a polar conjugation on an algebra. -/
theorem mirror_image_transport {M N : VonNeumannAlgebra H} {Ω : H} {u : Motion H}
    (h : StandardAt M Ω) (k : StandardAt N Ω) (hu : u Ω = Ω) (he : conjugate u M = N)
    (L : VonNeumannAlgebra H) :
    (mirror k).image (conjugate u L) = conjugate u ((mirror h).image L) := by
  have ht := mirror_transport h k hu he
  refine VonNeumannAlgebra.ext fun X => ?_
  rw [(mirror k).mem_image, mem_conjugate, mem_conjugate, (mirror h).mem_image]
  have hX : u.conjStarAlgEquiv.symm ((mirror k).push X) = (mirror h).push (u.conjStarAlgEquiv.symm X) := by
    refine ContinuousLinearMap.ext fun y => u.injective ?_
    change u (u.symm ((mirror k).push X (u y))) =
      u ((mirror h).act (u.symm (X (u ((mirror h).act y)))))
    rw [u.apply_symm_apply, Conjugation.push_apply, ← ht, u.apply_symm_apply, ht]
  rw [hX]

private theorem image_disk (w : ℂ) {s : ℝ} (hs : 0 < s) :
    (fun z => s • z + w) '' ball 0 1 = ball w s := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hs.le]
    exact mul_lt_of_lt_one_right hs (mem_ball_zero_iff.mp hy)
  · intro hz
    refine ⟨s⁻¹ • (z-w),?_,by dsimp only; rw [smul_inv_smul₀ hs.ne',sub_add_cancel]⟩
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,inv_mul_lt_iff₀ hs,mul_one]
    exact mem_ball_iff_norm.mp hz

private theorem image_flip (w : ℂ) {s : ℝ} (hs : 0 < s) (A : Set ℂ) :
    (fun z => s • z + w) '' (Corner.flip ⁻¹' ((fun z => s • z + w) ⁻¹' A)) = circle w s '' A := by
  have ht (z : ℂ) : circle w s (s • z + w) = s • Corner.flip z + w := by
    rw [circle,add_sub_cancel_right,flip_smul,sq,mul_smul,smul_inv_smul₀ hs.ne',add_comm]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨s • Corner.flip x + w,hx,by rw [ht,flip_twice]⟩
  · rintro _ ⟨x,hx,rfl⟩
    let z := s⁻¹ • (x-w)
    have he : s • z + w = x := by rw [smul_inv_smul₀ hs.ne',sub_add_cancel]
    refine ⟨Corner.flip z,?_,?_⟩
    · change s • Corner.flip (Corner.flip z) + w ∈ A
      rwa [flip_twice, he]
    · exact (ht z).symm.trans (congrArg _ he)

/-- It suffices to know the action for the unit disk. -/
theorem circles_of_invert (S : Space G T V) (h : Speed G T)
    (hd : planeNet G.net (ball 0 1) = disk G 1)
    (hl : ∀ (t : ℝ) (A : Set ℂ), IsOpen A →
      conjugate (scaling h t) (planeNet G.net A) = planeNet G.net ((fun z => Real.exp t • z) '' A))
    (hi : ∀ A : Set ℂ, IsOpen A → 0 ∉ A →
      (inversion h).image (planeNet G.net A) = planeNet G.net (Corner.flip ⁻¹' A)) : Circles G := by
  intro w s hs
  let u := translation T (plane w) * scaling h (Real.log s)
  let e := (Homeomorph.smulOfNeZero s hs.ne' : ℂ ≃ₜ ℂ).trans (Homeomorph.addRight w)
  have hΩ : u G.vacuum = G.vacuum := by
    change T.op (plane w) (scaling h (Real.log s) G.vacuum) = _
    rw [show scaling h (Real.log s) G.vacuum = G.vacuum from unitary_vacuum _ _ _, S.fixed]
  have hu (A : Set ℂ) (ho : IsOpen A) :
      conjugate u (planeNet G.net A) = planeNet G.net (e '' A) := by
    have h₁ : IsOpen ((fun z => s • z) '' A) := (Homeomorph.smulOfNeZero s hs.ne').isOpenMap A ho
    rw [conjugate_mul,hl _ _ ho,Real.exp_log hs,planeNet_open _ h₁,translate_eq S.covariant,
      shift_develop_image,planeNet_open _ (e.isOpenMap A ho),image_image]
    rfl
  have he : conjugate u (disk G 1) = planeNet G.net (ball w s) := by
    rw [← hd,hu _ isOpen_ball,← image_disk w hs]
    rfl
  have h₁ := disk_standard h one_pos
  have h₂ := h₁.transport hΩ he
  refine ⟨h₂,fun A ho hw => ?_⟩
  let B := e ⁻¹' A
  have hB : IsOpen B := ho.preimage e.continuous
  have hb : 0 ∉ B := by
    change s • (0 : ℂ) + w ∉ A
    rwa [smul_zero,zero_add]
  have hm := mirror_image_transport h₁ h₂ hΩ he (planeNet G.net B)
  have ha : e '' B = A := e.surjective.image_preimage A
  rw [hu _ hB,ha,show mirror h₁ = inversion h from rfl,hi _ hB hb,hu _ (isOpen_flip hB hb)] at hm
  exact hm.trans (congrArg _ (image_flip w hs A))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
