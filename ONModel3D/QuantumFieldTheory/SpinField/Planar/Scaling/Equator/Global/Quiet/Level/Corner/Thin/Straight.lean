module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Trim
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two thin bands about disjoint intervals on the line. The common
condition may vary arbitrarily inside the bands. Two fixed triangular
profiles cover all removals from the upper half-plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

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

variable {t : ℕ → ℝ} {V : Filter Light.Index} {f : Profile} {x y b d C : ℝ}

/-- A thin band about the real interval with centre x and radius a. -/
def slit (x a d : ℝ) : Set ℂ := {z | |z.re-x| < a ∧ |z.im| < d}

theorem slit_open (x a d : ℝ) : IsOpen (slit x a d) :=
  (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem slit_bounded (x a d : ℝ) : Bornology.IsBounded (slit x a d) :=
  InBand.bounded (x := x) (a := a) (h := d) (fun _ hz => hz)

theorem InBand.disjoint (hA : InBand x a d A) (hB : InBand y b h B)
    (hxy : a+b < |x-y|) : Disjoint A B := by
  refine disjoint_left.mpr fun z hz hu => ?_
  have hs := gap hxy (hB z hu).1
  exact (hA z hz).1.not_ge (hs.1.trans hs.2).le

private theorem covering_tent (x : ℝ) (ha : 0 < a) (hb : a < b) (hc : 0 < c) :
    ∃ f, Roof f ∧ 0 < f x ∧ (∀ v, 0 < f v → |v-x| < b) ∧ (∀ v, |v-x| < a → c ≤ f v) := by
  let k := c/(b-a)
  have hk : 0 < k := div_pos hc (sub_pos.mpr hb)
  have hb' := ha.trans hb
  refine ⟨tent x (k*b) k,Roof.hat (by positivity) hk,?_,fun v hv => ?_,fun v hv => ?_⟩
  · simp only [tent,sub_self,abs_zero,mul_zero,sub_zero]
    exact lt_max_of_lt_right (mul_pos hk hb')
  · have hh : 0 < k*b - k*|v-x| := lt_of_not_ge fun h => hv.not_ge (max_le le_rfl h)
    exact (mul_lt_mul_iff_right₀ hk).mp (sub_pos.mp hh)
  · have he : k*(b-a) = c := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
    refine le_max_of_le_right ?_
    rw [← mul_sub,← he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hv.le _) hk.le

private theorem slit_cover (hf : ∀ v, |v-x| < a → c ≤ f v) (hh : 0 < h) :
    ∀ z ∈ slit x a (c*h), z.im ≠ 0 → z ∈ opening (h • f) ∪ (slit x a (c*h) ∩ below 0) := by
  intro z hz hn
  rcases hn.lt_or_gt with hl | hl
  · exact .inr ⟨hz,hl⟩
  · refine .inl ⟨hl,show z.im < h * f z.re from ?_⟩
    have hs := (abs_lt.mp hz.2).2
    rw [mul_comm c h] at hs
    exact hs.trans_le (mul_le_mul_of_nonneg_left (hf _ hz.1) hh.le)

/-- The straight-edge estimate with variable conditions. -/
def Straight (G : Ground H) : Prop :=
  ∀ {x y a b c ε : ℝ}, 0 < a → 0 < b → a+b < |x-y| → 0 < c → 0 < ε →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ P Q Z, Changes (above 0) (slit x a (c*h)) (slit y b (c*h)) P Q Z →
      chargeAt G.vacuum (planeNet G.net P) (planeNet G.net Q) (planeNet G.net Z) ≤ ENNReal.ofReal (ε*h)

theorem straight_of_boxes [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (p : Boxes G) (u : RoofDual G) : Straight G := by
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
  have hp := pair_small q p u (ha.trans ha') (hb.trans hb') hs (hc.trans_le cl)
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

theorem straight [TopologicalSpace.SeparableSpace H] [V.NeBot] {U : Ultrafilter ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (q : Lower.Source G t V)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) :
    Straight G :=
  straight_of_boxes q (boxes q hν ht hV) (roof_dual q
    (Lower.Room.range (S := q.motion.system) hν rfl ht hV q.unit q.planar q.rigid
      (q.circles 1 one_pos) q.outer q.pairs q.enlarged))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
