module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Side
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Straight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Quantitative estimate for separated openings over two fixed intervals, allowing changes to the condition inside either interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Corner Corner.Thin
open Set
open Arm.Slot.Step.Jump
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open PulseWord.Algebra
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a w W h r c : ℝ} {A B : Set ℂ}

open Filter Loop.Time MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Notch (opening)
open scoped Topology

variable {t : ℕ → ℝ} {V : Filter Light.Index} {f g : Profile} {x y b d C : ℝ}

variable {ε : ℝ}
open UniqueCFT.Entropy.Notch (opening_open)

theorem separated_rate [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (p : RateBoxes G) (ha : 0 < a) (hxy : a+b < |x-y|) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A B, IsOpen A → IsOpen B →
      InBand x a (c*h) A → InBand y b (c*h) B → Sides G A B (ENNReal.ofReal (ε*rate h)) := by
  have hs : a < |x-y|-b := by linarith only [hxy]
  filter_upwards [sides_rate q p ha hs hc hε] with h hh
  intro A B ho hu hA hB
  exact hh x A B ho hu hA fun z hz => ⟨(gap hxy (hB z hz).1).2,(hB z hz).2⟩

theorem pair_rate [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (p : RateBoxes G) (u : RoofDual G)
    (ha : 0 < a) (hb : 0 < b) (hxy : a+b < |x-y|) (hc : 0 < c)
    (hf : Roof f) (hg : Roof g) (h₀ : 0 < g y)
    (hf₁ : ∀ v, 0 < f v → |v-x| < a) (hg₁ : ∀ v, 0 < g v → |v-y| < b)
    (hf₂ : ∀ v, f v ≤ c) (hg₂ : ∀ v, g v ≤ c) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A B, IsOpen A → IsOpen B →
      InBand x a (c*h) A → InBand y b (c*h) B →
      (∀ z ∈ A, z.im < 0) → (∀ z ∈ B, z.im < 0) →
      pair G (h • f) (h • g) A B ≤ ENNReal.ofReal (ε*rate h) := by
  have he : 0 < ε/4 := by positivity
  have hyx : b+a < |y-x| := by rwa [add_comm,abs_sub_comm]
  filter_upwards [separated_rate q p ha hxy hc he,separated_rate q p hb hyx hc he,
    removed_pair u hf hg,self_mem_nhdsWithin] with h hi hj hu hh
  have hh' : 0 < h := hh
  have hrate := rate_pos hh'
  intro A B ho hv hA hB hs ht
  have hX := in_opening hh' hf₁ hf₂
  have hY := in_opening hh' hg₁ hg₂
  have hfo := opening_open (roof_scale hf hh')
  have hgo := opening_open (roof_scale hg hh')
  have hn : (opening (h • g)).Nonempty :=
    ⟨⟨y,h*g y/2⟩,half_pos (mul_pos hh' h₀),half_lt_self (mul_pos hh' h₀)⟩
  have hd (v : ℝ) (hu : 0 < (h • f) v) (hv : 0 < (h • g) v) : False := by
    have h₁ := hf₁ v (pos_of_mul_pos_right hu hh'.le)
    have h₂ := hg₁ v (pos_of_mul_pos_right hv hh'.le)
    exact h₁.not_ge ((gap hxy h₂).1.trans (gap hxy h₂).2).le
  refine (pair_le q (roof_scale hf hh') (roof_scale hg hh') hd hn hu.1 hu.2.1 hu.2.2
    ho hv hA.bounded hB.bounded hs ht
    (hi _ _ hfo hgo hX hY) (hi _ _ hfo hv hX hB)
    (hj _ _ hgo ho hY hA) (hi _ _ ho hv hA hB)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

def RateStraight (G : Ground H) : Prop :=
  ∀ {x y a b c ε : ℝ}, 0 < a → 0 < b → a+b < |x-y| → 0 < c → 0 < ε →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ P Q Z, Changes (above 0) (slit x a (c*h)) (slit y b (c*h)) P Q Z →
      chargeAt G.vacuum (planeNet G.net P) (planeNet G.net Q) (planeNet G.net Z) ≤ ENNReal.ofReal (ε*rate h)

theorem straight_rate_of_boxes [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (p : RateBoxes G) (u : RoofDual G) : RateStraight G := by
  intro x y a b c ε ha hb hxy hc hε
  obtain ⟨a',ha',h₁⟩ := exists_between (show a < |x-y|-b by linarith only [hxy])
  obtain ⟨b',hb',h₂⟩ := exists_between (show b < |x-y|-a' by linarith only [h₁])
  have hs : a'+b' < |x-y| := by linarith only [h₂]
  obtain ⟨f,hf,-,hf₁,hf₂⟩ := covering_tent x ha ha' hc
  obtain ⟨g,hg,hg₀,hg₁,hg₂⟩ := covering_tent y hb hb' hc
  obtain ⟨F,_,hF⟩ := hf.height
  obtain ⟨K,_,hK⟩ := hg.height
  let C := max c (max F K)
  have cl : c ≤ C := le_max_left _ _
  have cf (v : ℝ) : f v ≤ C := (hF v).trans ((le_max_left _ _).trans (le_max_right _ _))
  have cg (v : ℝ) : g v ≤ C := (hK v).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hp := pair_rate q p u (ha.trans ha') (hb.trans hb') hs (hc.trans_le cl)
    hf hg hg₀ hf₁ hg₁ cf cg hε
  filter_upwards [hp,self_mem_nhdsWithin] with h hpair hh
  intro P Q Z hch
  have hh' : 0 < h := hh
  let A := slit x a (c*h) ∩ below 0
  let B := slit y b (c*h) ∩ below 0
  have hA : InBand x a' (C*h) A := fun _ hz =>
    ⟨hz.1.1.trans ha',hz.1.2.trans_le (mul_le_mul_of_nonneg_right cl hh'.le)⟩
  have hB : InBand y b' (C*h) B := fun _ hz =>
    ⟨hz.1.1.trans hb',hz.1.2.trans_le (mul_le_mul_of_nonneg_right cl hh'.le)⟩
  have hX : InBand x a' (C*h) (opening (h • f) ∪ A) := by
    rintro z (hz | hz)
    · exact in_opening hh' hf₁ cf z hz
    · exact hA z hz
  have hY : InBand y b' (C*h) (opening (h • g) ∪ B) := by
    rintro z (hz | hz)
    · exact in_opening hh' hg₁ cg z hz
    · exact hB z hz
  have ho : IsOpen A := (slit_open _ _ _).inter (open_below _)
  have hu : IsOpen B := (slit_open _ _ _).inter (open_below _)
  exact (trim q (roof_scale hf hh') (roof_scale hg hh') ho hu inter_subset_right
    inter_subset_right (hX.disjoint hY hs) hY.bounded
    ((slit_bounded ..).subset hch.probe) hch (slit_cover hf₂ hh') (slit_cover hg₂ hh')).trans
    (hpair A B ho hu hA hB (fun _ hz => hz.2) (fun _ hz => hz.2))

theorem straight_rate [TopologicalSpace.SeparableSpace H] [V.NeBot] {U : Ultrafilter ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (q : Lower.Source G t V)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) :
    RateStraight G :=
  straight_rate_of_boxes q (rate_boxes q hν ht hV) (roof_dual q
    (Lower.Room.range (S := q.motion.system) hν rfl ht hV q.unit q.planar q.rigid
      (q.circles 1 one_pos) q.outer q.pairs q.enlarged))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
