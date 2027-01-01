module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Panel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A local family acting on a posterior coefficient remains
local; its input loss depends only on the order and earlier loss. -/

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
open Finset (map_subset_map)
local notation "τ" => StatisticalMechanics.move

variable [Nonempty A] {r M N o : ℕ} {P Q : Letters A} {F : Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

open Integrability (field_order tariff tariff_nonneg)
open Update.Ring (input_two input_le)
open Jet (following)

theorem choice (d : ℕ) (hδ : 0 < δ) :
    ∃ ε ∈ Set.Ioc (0:ℝ) 1, ε+d*ε < δ/2 := by
  let v := (δ/4)/(1+(d:ℝ))
  have hv : 0 < v := by unfold v; positivity
  refine ⟨min v 1,⟨lt_min hv one_pos,min_le_right ..⟩,?_⟩
  have hh := mul_le_mul_of_nonneg_right (min_le_left v 1)
    (by positivity : 0 ≤ 1+(d:ℝ))
  rw [show v*(1+(d:ℝ)) = δ/4 from div_mul_cancel₀ _ (by positivity)] at hh
  linarith only [hh,hδ]

set_option maxHeartbeats 1900000 in
theorem Family.read (hw : Frame l L R S q hκ hc hν η)
    {U : Jet.Panel A X S}
    (g : Jet.Tame l R q (following q) U)
    (h : Family l L R (following q) V)
    (hr : Strong l R (fun s => 2*R s) (following q) V)
    (d : ℕ) :
    Family l L R q
      (fun s x i => reading hc (positive (hw.lower s i) hκ) d (U s x i).1 (V s x i)) := by
  obtain ⟨j,a,_,he⟩ := rough hw hr
  obtain ⟨u,h⟩ := h
  refine ⟨u+d+2,fun t => ?_⟩
  obtain ⟨k,hk,h⟩ := h t
  let K₀ := max k j
  have hk' : 2 ≤ K₀ := hk.trans (le_max_left ..)
  have hi := (input_two d (by omega : 0 < K₀)).trans (input_le _ _)
  obtain ⟨e,he',hg⟩ := field hw g (field_order d K₀ t u) (hi.trans (le_max_left ..))
  refine ⟨input d K₀,hi,fun B δ hδ => ?_⟩
  obtain ⟨ε,hε,hε'⟩ := choice d hδ
  have ht := charge (wider B) (3*d) (tariff m d) (tariff_nonneg ..) hε'
  filter_upwards [h (wider B) ε hε.1,he B,hg B ε hε.1,hw.step,hw.time B,hw.capacity d B,
    hw.error d K₀ a B t hk' he' (δ/2),hw.top.eventually ht,
    hw.top.eventually (gain_later 2 (half_lt_self hδ)),
    hw.top.eventually_ge_atTop (m+34),hw.top.eventually_ge_atTop (span d)]
    with s hs hR hH hstep ht hS herr hb hsum hm hd x hx i hi'
  have hB : B ≤ wider B := by unfold wider; omega
  have hf := (hs x hx i (hi'.mono hB)).mono (le_max_left k j) le_rfl le_rfl le_rfl
  have h₀ := (hstep i (ht i hi')).1
  have hh := hH x hx i hi'
  have hp := hR x hx i hi'
  intro n hn v hv hV f z T hz htest
  obtain ⟨p,r,hp',hr,rfl⟩ := child hw.interior hv
  let M := after m d n (L s)
  obtain ⟨hmargin,hM⟩ := margin m n d (L s)
  have hupper : M ≤ room (wider B) (L s) := after_bound hm hd hn
  have h₁ : m+n ≤ M := by have := hmargin.1; unfold M; omega
  obtain ⟨h₂,h₃⟩ := covers hS hp' hupper
  have h₄ := (map_subset_map.mpr (box_subset h₁)).trans h₃
  let h₅ := move_inside hr (le_refl (m+n))
  have hq := positive (hw.lower s i) hκ
  have hz' := positive (hw.lower s (i+1)) hκ
  have h₆ := htest.placed hq h₀.homogeneous (by omega) h₅
  have h₇ := herr i hi' (V s x i) (U s x i).1 (fun N hN f =>
    (hp N hN f).trans (mul_le_mul_of_nonneg_left (Reverse.normAt_mono _ (le_max_right k j) f)
      (mul_nonneg (gain_pos ..).le (by positivity))))
    (hh.mono (le_max_left ..) le_rfl (gain_mono hε.2 _))
    hp' ⟨hM,hupper⟩ hmargin h₁ h₄ h₂ _ hz h₆.high
  have h₈ := price hc hq hz' h₀.homogeneous h₀.push he' hk' (gain_pos ..) hh hf
    (gain_pos ..).le (box_subset (spread_mono hB _) hp') hupper h₁ h₂
    ((gain_mono (neg_le_neg (Nat.cast_le.mpr hB)) _).trans hz) h₆
  rw [gain_pow,← gain_add] at h₈
  rw [translated m hV hr h₄]
  rw [two_mul] at hsum
  have triangle (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa only [sub_zero] using abs_sub_le x y 0
  refine (triangle _ _).trans (le_trans (add_le_add h₇ h₈) ?_)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hb _ hupper) htest.scale)).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hsum htest.scale)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
