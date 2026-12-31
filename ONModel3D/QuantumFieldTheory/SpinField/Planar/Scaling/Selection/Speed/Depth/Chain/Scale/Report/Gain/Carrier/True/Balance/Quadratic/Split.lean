module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Admissible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Assigned
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Abel

/-! Split off the physical charge. The remaining comparison uses the
transferred left potential and the right posterior on the same finite word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open Tier (Route Slim)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k N : ℕ} {K : Channel (width m) A} {μ : Schedule} {r : Route A (Word A m)}
    {p p' q q' : Letters A} {f f' g g' : ∀ r, Word A r → ℝ}
    {hq : ∀ S x, 0 < entries q S x} {hq' : ∀ S x, 0 < entries q' S x}
    {hh : Homogeneous q} {hh' : Homogeneous q'} {ht : K.push q = q'}
    {d D e M ε : ℝ}

omit [Nonempty A] in
theorem sum_variation (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hk : 1 ≤ k) (hd : 0 < d) (hf : Decays p (2*k) d D f) (hg : Decays q (2*k) d D g) :
    summed q (Relative.variation p q f g) = summed q (sharpen p q f) - summed q g := by
  have hs := Tier.sharpen_decays hp hq (by omega) hf
  refine (Transport.summed_hasSum hd hk (Tier.variation_decays hp hq (by omega) hf hg)).unique ?_
  refine ((Transport.summed_hasSum hd hk hs).sub (Transport.summed_hasSum hd hk hg)).congr_fun ?_
  intro i
  simp only [Pi.sub_apply,Relative.variation,← Meet.Correction.expand_apply,map_sub]

theorem Charged.approx (h : Charged μ r hh hh' hq hq' ht k d D g g')
    (hk : 2 ≤ k) (hd : 0 < d) (hN : 16 ≤ N) :
    ApproxShifts hh' hq' k d (2*D) (D*exp (-(d*N)))
      (summed q' g' - (advance hh hq ht (summed q g) +
        (Hilbert.tests q').expand (box N) (source μ r q q' hq hq' N))) := by
  obtain ⟨U,_,⟨a,B,hB,he⟩,hU⟩ := h
  obtain ⟨c,hc⟩ := hU N hN
  rw [expand_offset] at hc
  refine ⟨a+c,fun u => summed q' (B u),fun u => slim_layers hq' hk hd (hB u),?_⟩
  rw [add_smul,flow,add_right_comm (a • _),← he]
  convert hc using 1
  abel

theorem split_raw (hp : ∀ S x, 0 < entries p S x) (hp' : ∀ S x, 0 < entries p' S x)
    (h : Charged μ r hh hh' hq hq' ht (2*k) d D g g')
    (hk : 1 ≤ k) (hd : 0 < d) (he : e ≤ d) (hN : 16 ≤ N)
    (hf : Decays p (2*k) d D f) (hf' : Decays p' (2*k) d D f')
    (hg : Decays q (2*k) d D g) (hg' : Decays q' (2*k) d D g')
    (hx : ApproxShifts hh' hq' (2*k) e M ε
      (summed q' (sharpen p' q' f') - (advance hh hq ht (summed q (sharpen p q f)) +
        (Hilbert.tests q').expand (box N) (source μ r q q' hq hq' N)))) :
    ApproxShifts hh' hq' (2*k) e (M+2*D) (ε+D*exp (-(d*N)))
      (summed q' (Relative.variation p' q' f' g') -
        advance hh hq ht (summed q (Relative.variation p q f g))) := by
  rw [sum_variation hp hq hk hd hf hg,sum_variation hp' hq' hk hd hf' hg',map_sub]
  convert hx.sub ((h.approx (by omega) hd hN).mono he le_rfl le_rfl) (by omega) using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
