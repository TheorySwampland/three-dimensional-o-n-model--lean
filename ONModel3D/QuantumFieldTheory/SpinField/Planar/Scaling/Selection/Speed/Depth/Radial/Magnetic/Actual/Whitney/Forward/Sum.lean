module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Line.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Initial
import Mathlib.Tactic.Positivity

/-! Use exponential localization to commute finite combinations with the sum over all potential layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward

open Filter Finset Reference MeasureTheory
open Recovery.Letter (Word)
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale sharpen)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub zero_decays sharpen_decays
  zeroMean_sum zeroMean_decays Slim lp_smul)
open Chain.Scale.Report.Gain.Carrier.Balance (NormLE ApproxShifts flow)
open Update (Layers)
open scoped Classical

variable {A I T : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter I} {p q : I → Letters A} {a : I → ℝ} {d k n : ℕ}
    {F G H U V : I → Layers A} {D e b : ℝ}
    {hp : ∀ i S x, 0 < entries (p i) S x} {hh : ∀ i, Homogeneous (p i)}
    {X Y : ∀ i, Hilbert (p i)} {S : Finset T}

def Light (l : Filter I) (p : I → Letters A) (k : ℕ) (F : I → Layers A) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ i in l, Decays (p i) k c C (F i)

theorem Light.lower (h : Light l p k F) (hd : d ≤ k) : Light l p d F := by
  obtain ⟨c,hc,C,hC,h⟩ := h
  exact ⟨c,hc,C,hC,h.mono fun _ hi => hi.mono hd le_rfl le_rfl⟩

theorem Light.add (h : Light l p k F) (hg : Light l p k G) (hk : 1 ≤ k) :
    Light l p k (fun i => F i + G i) := by
  obtain ⟨c,hc,C,hC,h⟩ := h
  obtain ⟨e,he,E,hE,hg⟩ := hg
  refine ⟨min c e,lt_min hc he,C+E,add_pos hC hE,?_⟩
  filter_upwards [h,hg] with i hi hj
  exact Residual.sum_layers hk (hi.mono le_rfl (min_le_left ..) le_rfl)
    (hj.mono le_rfl (min_le_right ..) le_rfl)

theorem Light.sub (h : Light l p k F) (hg : Light l p k G) (hk : 1 ≤ k) :
    Light l p k (fun i => F i - G i) := by
  obtain ⟨c,hc,C,hC,h⟩ := h
  obtain ⟨e,he,E,hE,hg⟩ := hg
  refine ⟨min c e,lt_min hc he,C+E,add_pos hC hE,?_⟩
  filter_upwards [h,hg] with i hi hj
  exact decays_sub hk (hi.mono le_rfl (min_le_left ..) le_rfl)
    (hj.mono le_rfl (min_le_right ..) le_rfl)

theorem Light.scale (h : Light l p k F) (t : ℝ) :
    Light l p k (fun i => t • F i) := by
  obtain ⟨c,hc,C,hC,h⟩ := h
  exact ⟨c,hc,|t| * C+1,by positivity,h.mono fun _ hi =>
    (hi.scale t).mono le_rfl le_rfl (le_add_of_nonneg_right zero_le_one)⟩

theorem Light.center (h : Light l p k F) (hk : 1 ≤ k) :
    Light l p k (fun i => Update.Power.center (p i) (F i)) := by
  obtain ⟨c,hc,C,hC,h⟩ := h
  exact ⟨c,hc,C+C,add_pos hC hC,h.mono fun _ hi => zeroMean_decays hk hi⟩

theorem Light.move (h : Light l p k F) (hk : 1 ≤ k)
    (hp : ∀ i S x, 0 < entries (p i) S x) (hq : ∀ i S x, 0 < entries (q i) S x) :
    Light l q k (fun i => sharpen (p i) (q i) (F i)) := by
  obtain ⟨c,hc,C,hC,h⟩ := h
  exact ⟨c,hc,2*C,mul_pos two_pos hC,h.mono fun i hi => sharpen_decays (hp i) (hq i) hk hi⟩

theorem Light.sum {G : T → I → Layers A} (hk : 1 ≤ k)
    (h : ∀ j ∈ S, Light l p k (G j)) :
    Light l p k (fun i => ∑ j ∈ S, G j i) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,one_pos,1,one_pos,.of_forall fun i => ?_⟩
    simp only [sum_empty]
    exact (zero_decays hk).mono le_rfl le_rfl zero_le_one
  | @insert j s hj ih =>
    have h₀ := h j (mem_insert_self ..)
    have h₁ := ih (fun i hi => h i (mem_insert_of_mem hi))
    simpa only [sum_insert hj] using h₀.add h₁ hk

theorem Light.sum_add (h : Light l p 2 F) (hg : Light l p 2 G) :
    ∀ᶠ i in l, summed (p i) (F i + G i) = summed (p i) (F i) + summed (p i) (G i) := by
  obtain ⟨c,hc,C,_,h⟩ := h
  obtain ⟨e,he,E,_,hg⟩ := hg
  filter_upwards [h,hg] with i hi hj
  exact Residual.summed_add le_rfl (lt_min hc he)
    (hi.mono le_rfl (min_le_left ..) le_rfl) (hj.mono le_rfl (min_le_right ..) le_rfl)

theorem Light.sum_sub (h : Light l p 2 F) (hg : Light l p 2 G) :
    ∀ᶠ i in l, summed (p i) (F i - G i) = summed (p i) (F i) - summed (p i) (G i) := by
  obtain ⟨c,hc,C,hC,h⟩ := h
  obtain ⟨e,he,E,hE,hg⟩ := hg
  filter_upwards [h,hg] with i hi hj
  exact Overlap.summed_difference (lt_min hc he)
    (hi.mono le_rfl (min_le_left ..) (le_add_of_nonneg_right hE.le))
    (hj.mono le_rfl (min_le_right ..) (le_add_of_nonneg_left hC.le))

theorem Light.distribute {G : T → I → Layers A} (h : ∀ j ∈ S, Light l p 2 (G j)) :
    ∀ᶠ i in l, summed (p i) (∑ j ∈ S, G j i) = ∑ j ∈ S, summed (p i) (G j i) := by
  induction S using Finset.induction_on with
  | empty =>
    refine .of_forall fun i => ?_
    rw [sum_empty,sum_empty]
    simpa only [zero_smul] using (summed_scale (p := p i) 0 0)
  | @insert j s hj ih =>
    have h₀ := h j (mem_insert_self ..)
    have h₁ : ∀ i ∈ s, Light l p 2 (G i) := fun i hi => h i (mem_insert_of_mem hi)
    have hs := Light.sum (G := G) (S := s) (by decide : 1 ≤ 2) h₁
    filter_upwards [ih h₁,h₀.sum_add hs] with i hi he
    rw [sum_insert hj,sum_insert hj,he,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward
end
