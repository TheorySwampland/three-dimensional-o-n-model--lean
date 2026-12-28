module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Envelope.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer

/-! One fixed slit reduces the excess at length eight to the price
of the two tips. The opposite arm may be sent to infinity at this
same lattice radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Envelope

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse
open Window.Pulse.Tube (Box)
open Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {b C d l r : ℝ}

theorem arm_le (hs : StripEntropy S b) (hr : 0 < r) :
    excess S r (8*r) ≤ excess S r ((4:ℝ)^2*r) := by
  have hh := (Tube.arm_mono hs (log r)) (by norm_num : (8:ℝ) ∈ Ici 0)
    (by norm_num : (4:ℝ)^2 ∈ Ici 0) (by norm_num)
  change Tube.arm S 8 (log r) ≤ Tube.arm S ((4:ℝ)^2) (log r) at hh
  rwa [Tube.arm,Tube.arm,exp_log hr,mul_comm r 8,mul_comm r ((4:ℝ)^2)] at hh

/-- The slit may initially be tested relative to a finite-radius bound. -/
def Small (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → l ≤ 1/2 → ∀ η > (0:ℝ), ∃ e : ℝ, 0 < e ∧ e < l ∧
    ∀ᶠ r in atTop, ∀ B, 0 ≤ B → Within S r B → middle S r l e ≤ η*(1+B)

theorem of_slit (hm : Slit S) : Small S := by
  intro l hl hu η hη
  obtain ⟨e,he,he',hx⟩ := hm l hl hu η hη
  refine ⟨e,he,he',?_⟩
  filter_upwards [hx] with r hr B hB _
  exact hr.trans (le_mul_of_one_le_right hη.le (le_add_of_nonneg_right hB))

theorem trial (h : Box S Λ R) (ht : TranslationInvariant S)
    (hc : 0 ≤ C) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω C d)
    (hm : Small S) (hl : 0 < l) (hu : l ≤ 1/2) :
    ∃ K : ℝ, ∀ᶠ r in atTop, ∀ B, 0 ≤ B → Within S r B →
      excess S r (8*r) ≤ K + ((1/4)*(1+B)) + (west S r l + east S r l) := by
  have hs := h.entropy ht
  obtain ⟨e,he,he',hx⟩ := hm l hl hu (1/4) (by norm_num)
  refine ⟨C*(14+4+2*4/e),?_⟩
  filter_upwards [hx,eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop he).eventually_ge_atTop d] with r hm' hr hd B hB hw'
  have hmid := hm' B hB hw'
  refine (arm_le hs hr).trans ?_
  have hv : 0 ≤ (4:ℝ)^2*r := by positivity
  apply le_of_tendsto ((tendsto_contact hs.submod ht hs.nonneg r hv).comp
    (tendsto_id.atTop_mul_const hr))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with w hw'
  have hp := (abs_le.mp (local_error hs.submod h.exterior hr hl
    (show 2*l ≤ (4:ℝ)^2 by linarith only [hu]) (show 2*l ≤ w by linarith only [hu,hw']) e)).2
  have hj := trial_bound hs h hw hc le_rfl he (he'.le.trans (hu.trans (by norm_num)))
    he'.le hr hd (zero_le_one.trans hw')
  change contact S r ((4:ℝ)^2*r) (w*r) ≤ _
  refine (sub_le_iff_le_add.mp hp).trans
    ((add_le_add (add_le_add le_rfl hmid) hj).trans_eq ?_)
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Envelope
end
