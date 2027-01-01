module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Close the linear prediction part of the equation along the
ancestral walk. Only the center bound and the localized forcing
are used, with no invariance of the signed rows assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable [Nonempty A] {r M N o : ℕ} {P Q : Letters A} {F : Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Row A N} {C : ℝ} {i : ℕ}

theorem triangle {e x y z T : ℝ} (hx : |x| ≤ e*T) (hy : |y-z| ≤ e*T) :
    |x+y| ≤ 2*e*T + |z| := by
  have ht : |y| ≤ |y-z|+|z| := by simpa only [sub_zero] using abs_sub_le y z 0
  exact (abs_add_le _ _).trans ((add_le_add hx (ht.trans (add_le_add hy le_rfl))).trans_eq
    (by ring))

set_option maxHeartbeats 1400000 in
theorem transport (hw : Frame l L R S q hκ hc hν η)
    (h : Strong l R (fun s => 2*R s+1) q V)
    (g : Family l L R q W)
    (he : ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, ∀ f, V s x i f =
      W s x i f + V s x (i+1) (Reverse.predict hc hκ (hw.lower s) (S s) i f)) :
    Family l L R q V := by
  obtain ⟨u,h⟩ := initial hw h
  obtain ⟨u',g⟩ := g
  refine conclude (m := m) hw.top ⟨max u u',fun t => ?_⟩
  obtain ⟨k,a,hk,h⟩ := h t
  obtain ⟨j,hj,g⟩ := g t
  let K' := max j (input 0 k)
  have hkj : k ≤ input 0 k := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^(0+1))).trans
    (Update.Ring.input_le _ _)
  refine ⟨K',hj.trans (le_max_left ..),fun B ε hε => ?_⟩
  let J := max (wider B) (2*B)
  have hB : B ≤ J := (show B ≤ wider B by unfold wider; omega).trans (le_max_left ..)
  filter_upwards [h B ε hε,g J ε hε,he,hw.time (2*B),hw.top.eventually_ge_atTop 1,
    hw.transfer k a K' B t (max u u') hk (le_max_right ..) ε] with s hs gs he ht hL hf x hx
  obtain ⟨hs,hp⟩ := hs x hx
  refine ⟨hs.mono (hkj.trans (le_max_right ..)) (le_max_left ..)
    (le_mul_of_one_le_left (gain_pos ..).le (by norm_num)),?_⟩
  intro i hi n hn a ha v hv h' f z T hz htest
  obtain ⟨p,r,hp',hr,rfl⟩ := parent hw.interior hv
  obtain ⟨g,hg,hg'⟩ := hf i hi _ (hp _ (hi.next hL)) n hn r hr f hz htest
  obtain ⟨hu,hg'⟩ := hg' p (box_subset (Nat.pow_le_pow_right (by decide) ha) hp')
  refine ⟨p,hp',hu,g,hg,?_⟩
  rw [he x hx i (ht _ hi)]
  refine triangle ?_ (hg' h' hu)
  have hv' : width m • p+r ∈ box (spread J (L s)) := by
    refine box_subset (Nat.pow_le_pow_right (by decide) ?_) hv
    unfold J wider
    have hu := Nat.mul_le_mul_right (L s)
      (show B+1 ≤ max (B+6) (2*B) by omega)
    rw [add_mul,one_mul] at hu
    omega
  exact gs x hx i (hi.mono (le_max_right ..)) n
    ((show n ≤ room (wider B) (L s) by omega).trans (room_mono (le_max_left ..) _))
    _ hv' h' f ((gain_mono (neg_le_neg (Nat.cast_le.mpr hB)) _).trans hz)
    (htest.mono (le_max_left ..) (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
