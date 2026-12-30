module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Transit
import Mathlib.Tactic.Linarith

/-! Private randomization independently at each site preserves the two-region separation estimate for the joint report and for its coarse projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Readout (Reads Separated expect)
open scoped Classical
open Carrier
open Critical Stress.Fixed
local notation "Ω" => SpinConfiguration 2

variable {A B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {K : A → Law B} {f g : (Site → A × B) → ℝ} {V W : Finset Site}
    {d c J : ℝ}

private def rows (K : A → Law B) (w : Site → A) : Reference.Sensor Ω B :=
  ⟨fun _ i => K (w i),fun _ _ => measurable_const⟩

private def mixedMean (K : A → Law B) (f : (Site → A × B) → ℝ) (w : Site → A) :=
  ∫ y, f (merge (w,y)) ∂(rows K w).given (PhaseDiagram.XY.aligned)

omit [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
private theorem held (hf : Reads V f) (w : Site → A) :
    Reads V (fun y => f (merge (w,y))) :=
  ⟨fun _ _ he => hf.support fun i hi => Prod.ext rfl (he i hi),fun _ => hf.pos _,fun _ => hf.unit _⟩

private theorem expand (K : A → Law B) (w : Site → A)
    {F : Pattern (A × B) V → ℝ} (hF : ∀ u, f u = F (V.restrict u)) :
    mixedMean K f w = ∑ y : Pattern B V,
      (∏ i, (K (w i.val)).mass (y i))*F (zipped (V.restrict w) y) := by
  unfold mixedMean
  simp_rw [hF]
  exact Spin.pick_mean (rows K w) (PhaseDiagram.XY.aligned) Subtype.val_injective
    (fun y => F (zipped (V.restrict w) y))

variable [Nonempty A]

private theorem reads_mean (K : A → Law B) (hf : Reads V f) : Reads V (mixedMean K f) := by
  refine ⟨?_,fun _ => integral_nonneg fun _ => hf.pos _,fun w => ?_⟩
  · obtain ⟨F,hF⟩ := Spin.read_word hf.support
    intro w u he
    have hw : V.restrict w = V.restrict u := funext fun i => he _ i.property
    rw [expand K w hF,expand K u hF,hw]
    exact sum_congr rfl fun _ _ => congrArg (· * _) (prod_congr rfl fun i _ => by rw [he _ i.property])
  · exact (integral_mono (Spin.word_integrable (held hf w).support _)
      (integrable_const 1) (held hf w).unit).trans_eq (by simp)

omit [Nonempty A] in
private theorem mean_mul (K : A → Law B) (hf : Reads V f) (hg : Reads W g) (hd : Disjoint V W) :
    mixedMean K (f*g) = mixedMean K f * mixedMean K g :=
  funext fun x => Spin.zone_mul (rows K x) (PhaseDiagram.XY.aligned) hd (held hf x).support (held hg x).support

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {z : Letters (A × B)} {q : Letters B}

private theorem joint_mean (a : Link K p z q) (hf : Reads V f) :
    expect z f = expect p (mixedMean K f) := by
  obtain ⟨F,hF⟩ := Spin.read_word hf.support
  let H (x : Pattern A V) := ∑ y : Pattern B V, (∏ i, (K (x i)).mass (y i))*F (zipped x y)
  have h (w : Site → A) : mixedMean K f w = H (V.restrict w) := expand K w hF
  unfold Reflect.Readout.expect
  simp_rw [hF,h]
  rw [Meet.Bulk.cylinder,Meet.Bulk.cylinder,a.both,sum_zipped]
  refine sum_congr rfl fun x _ => ?_
  change (∑ y, (entries p V x * ∏ i, (K (x i)).mass (y i))*F (zipped x y)) = _
  simp only [H,mul_assoc,mul_sum]

theorem Link.separated (a : Link K p z q) (h : Separated p d c J) :
    Separated z d c J := by
  refine ⟨h.pos,h.small,h.gap,h.power,?_⟩
  intro i r t V f g hf hg hd hl
  have hr : r ≤ t := by
    have ht := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) t)
      (Real.rpow_le_one h.pos.le h.small h.gap.le)
    exact Nat.cast_le.mp (show (r:ℝ) ≤ t by linarith only [hl,ht])
  have hv : Disjoint (window r i) V :=
    hd.symm.mono_left (Finset.map_subset_map.mpr (Critical.Cut.box_subset hr))
  rw [joint_mean a (hf.mul hg),mean_mul K hf hg hv,joint_mean a hf,joint_mean a hg]
  exact h.test (reads_mean K hf) (reads_mean K hg) hd hl

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
private theorem snd_reads {f : (Site → B) → ℝ} (hf : Reads V f) :
    Reads V (fun w : Site → A × B => f (Prod.snd ∘ w)) :=
  ⟨fun _ _ he => hf.support fun i hi => congrArg Prod.snd (he i hi),
    fun _ => hf.pos _,fun _ => hf.unit _⟩

omit [Nonempty A] in
private theorem snd_mean (a : Link K p z q) {f : (Site → B) → ℝ} (hf : Reads V f) :
    expect q f = expect z (fun w => f (Prod.snd ∘ w)) := by
  obtain ⟨F,hF⟩ := Spin.read_word hf.support
  unfold Reflect.Readout.expect
  simp_rw [hF]
  rw [Meet.Bulk.cylinder]
  exact (a.second F).symm.trans
    (Meet.Bulk.cylinder (V := V) z (fun y => F (Prod.snd ∘ y))).symm

theorem Link.out_separated (a : Link K p z q) (h : Separated p d c J) :
    Separated q d c J := by
  have hz := a.separated h
  refine ⟨h.pos,h.small,h.gap,h.power,?_⟩
  intro i r t V f g hf hg hd hl
  rw [snd_mean a (hf.mul hg),snd_mean a hf,snd_mean a hg]
  exact hz.test (snd_reads hf) (snd_reads hg) hd hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
