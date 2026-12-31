module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Remove
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Slim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Input
import Mathlib.Tactic.Positivity

/-! Sufficient one-step bounds for feeding an invariant residual
back into the physical interior estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Finset Filter Reference
open Meet.Reading (Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays canon summed_scale summed_sum)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average average_apply average_carry
  average_input zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Update (Layers Invariant)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hh : Homogeneous p} {β : Group3 →* Equiv.Perm A}
    {m k n : ℕ} {K : Channel (width m) A} {b d D E B : ℝ} {H G : Layers A}
    {X Y Z : Hilbert p}

open MeasureTheory
open Meet (PositiveScale)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Step Start)
open Chain.Scale.Report.Gain.Carrier.Tier (center_input)
local notation "Ω" => SpinConfiguration 2

theorem start (hk : 1 ≤ k) (hd : 0 < d) (h : Decays p (2*k) d D H)
    (hi : Invariant β H) : Start β p H k d (D+D) :=
  fun hh => ⟨_,center_input hh hk hd h hi⟩

variable {I : Type} {l : Filter I} {y : I → ℝ} {ν : ProbabilityMeasure Ω} {η : ℝ}

theorem step (hr : Rough ν η) (hy : PositiveScale l y)
    (m k n : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (hd : 0 < d) (hb : 0 < b) (u : ℕ) :
    ∃ c > (0:ℝ), ∃ e > (0:ℝ), ∀ᶠ s in l,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      {q z : Letters A} {H G : Layers A}
      (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
      (hs : Update.Ring.Step ν hc q z η) (hh : Homogeneous z),
      Respects β K → Symmetric β q → Symmetric β z →
      Decays q (2*(2*n)) d 1 H → Decays z (2*n) d 1 G →
      Invariant β H → Invariant β G →
      ApproxShifts hh hz (2*n) b (y s^(-(u:ℝ))) (y s^2)
        (summed z G - advance hs.homogeneous hq hs.push (summed q H)) →
      Step β K q z H G k n c (y s^((15:ℝ)/8)) e (y s^(-((u+1:ℕ):ℝ))) := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨a,ha,T,hT,hr⟩ := hr n hn' m d hd
  obtain ⟨c,hc,he⟩ := remove hy (lt_min ha hb) hT u
  refine ⟨c,hc,min a b/2,half_pos (lt_min ha hb),?_⟩
  filter_upwards [he] with s he A _ _ _ _ β K hC q z H G hq hz hs hh hK hq' hz' hH hG hi hj h
  have ht := hr hC hq hz hs hh hH hG
  have hx := he hn' (ht.mono (min_le_left _ _) le_rfl) (h.mono (min_le_right _ _) le_rfl le_rfl)
  obtain ⟨W,hw,hW⟩ := hx.admissible hz' hK hz hn' hc (half_pos (lt_min ha hb)) (by
    rw [map_sub,hq'.project_advance hK hz',fixed hz hn' hd hz' hK hG hj,
      fixed hq (by omega : 1 ≤ 2*n) hd hq' hK hH hi])
  rw [add_halves] at hw
  intro _ _ _ _
  refine ⟨W,hw,?_⟩
  rw [sub_add_eq_sub_sub]
  exact hW.mono (by omega) le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
