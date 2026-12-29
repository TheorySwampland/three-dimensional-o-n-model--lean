module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Slit.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The prior at the two ends of the diameter is paid by two
curved frames. The rest of the slit is the existing narrow-layer test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

open Arm.Opening
open StatisticalMechanics
open NonGaussian (betaChi)
open Window.Pulse.Tube (Box)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
  {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {α : ℝ}

theorem slit_of (h : Box S Λ R) (hn : Narrow Λ R) (hα : 0 < α)
    (hb : Shoulder.Estimate S .curved α) : Arm.Buffer.Slit S := by
  obtain ⟨p₀,C,hp₀,_,hc⟩ := local_of hb
  intro l hl hu η hη
  obtain ⟨p,⟨hp,hp'⟩,hpη⟩ := Ends.choose hp₀ hα (by positivity : 0 < η/4) C
  let s := min (1/65536) (min (l/1024) (p*l))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/65536 := min_le_left ..
  have h₁ : s ≤ l/1024 := (min_le_right ..).trans (min_le_left ..)
  have h₂ : s ≤ p*l := (min_le_right ..).trans (min_le_right ..)
  have hx : s^2/4 ≤ 1/8 := by nlinarith only [hs,hs']
  have hy : s^2/4 ≤ l := by nlinarith only [hs,hs',h₁]
  have hn' : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo 0 (min l (s^2/4/8)) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨e,he,hm⟩ := (hn'.and
    (hn (s^2/4) (by positivity) hx (η/4) (by positivity))).exists
  refine ⟨e,he.1,(lt_min_iff.mp he.2).1,?_⟩
  filter_upwards [hm,eventually_gt_atTop (0:ℝ)] with r hr hpos
  have hf := Slit.bound h.submod hc hpos hl hu ⟨hp,hp'.trans (min_le_left ..)⟩
    hs hs' h₁ h₂ e
  have ha := Arm.Opening.middle_le h hpos hy hu (lt_min_iff.mp he.2).2.le hr
  linarith only [ha,hf,hpη]

theorem slit (hν : IsFreeBoundaryState betaChi ν) : Arm.Buffer.Slit (Plane.entropy ν) :=
  slit_of (Plane.box hν) Guard.narrow_layer (show (0:ℝ) < 1/64 by norm_num)
    (shoulder hν (by norm_num) (by norm_num))

theorem exact_fine (hν : IsFreeBoundaryState betaChi ν) : Arm.Fine (Plane.entropy ν) :=
  fine hν (slit hν)

theorem exact_coarse (hν : IsFreeBoundaryState betaChi ν) : Arm.Coarse (Plane.entropy ν) :=
  coarse hν (slit hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
