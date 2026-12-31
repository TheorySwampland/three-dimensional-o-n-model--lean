module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compress a stationary cylinder up to its first clearance scale. The initial prediction is kept explicitly for the low-band test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction Track fraction shrink shrink_eq within beyond band
  tiled component_mem add_tangent variation_cost)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent)
open Meet.Reading (Hilbert)
open Carrier.Balance (NormLE FixedOn)
open Spectrum (Base Admitted)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n k j r t : ℕ} {q : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {x : Base β K q} {F : Hilbert q}
    {R s : Spacing} {α κ d D c C b B e E : ℝ}
    {H X Z : Field 2 → ℝ} {V : Field 2 → A → ℝ} {Y : ℕ → Field 2 → ℝ}

open Letter.Packet.Field.Model (ball)

namespace Scene

variable (v : Scene x R κ)

def word (x : Base β K q) (n : ℕ) (F : Hilbert q) (y : Word A n) :=
  (Hilbert.sample q x.strict).average (box n) y F

omit [Nonempty A] in
theorem expand_word (hf : FixedOn x.strict n F) :
    F = (Hilbert.tests q).expand (box n) (word x n F) := by
  have he := hf n le_rfl
  change (Hilbert.sample q x.strict).localize (box n) F = F at he
  rw [Meet.Reading.Sample.localize_apply] at he
  exact he.symm

omit [Nonempty A] in
theorem cylinder (f : (↥(box n) → A) → ℝ) : Local (ball n) (mean v.W n f) :=
  ⟨mean_ball v.actual.inside v.actual.narrow n f,⟨_,abs_mean_le v.W n f⟩⟩

omit [Nonempty A] in
theorem price (f : (↥(box n) → A) → ℝ) (r p : ℕ) (hp : 0 < p) :
    lpNorm (mean v.W n f ∘ Letter.Packet.Sensor.D v.Δ r) p v.μ.toMeasure ≤
      lpNorm ((Hilbert.tests q).expand (box n) f) p q.toMeasure := by
  refine le_trans (le_of_eq ?_) (mean_norm v.actual.draw hp n f)
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (mean_mem v.W n f v.μ p).aestronglyMeasurable
    (Letter.Packet.Sensor.preserving v.conformal r))


theorem initial (h : Admitted x F) (hf : FixedOn x.strict n F)
    (ht : 2*((n:ℝ)+1)/(width (extent m t):ℝ) < R.val/2) :
    let r := extent m t
    let X := mean v.W n (word x n F) ∘ Letter.Packet.Sensor.D v.Δ r
    ∃ (Y : ℕ → Field 2 → ℝ) (V : Field 2 → A → ℝ),
      Annulus.Track v.μ v.Δ R m Y ∧ Prediction v.μ R X (Y 0) ∧
      v.Stage r (Y 0) ((x.step^(t+1)) F) V ∧
      ∀ p : ℕ, 2 ≤ p →
        lpNorm (Y 0) p v.μ.toMeasure ≤ lpNorm F p q.toMeasure ∧
        lpNorm (Variation V) p v.μ.toMeasure ≤
          6*(width r:ℝ)^3 * lpNorm F p q.toMeasure := by
  intro r X
  let f := word x n F
  have hx : F = (Hilbert.tests q).expand (box n) f := expand_word hf
  have hX : Local (shrink (ball n) r) X :=
    (v.cylinder f).scale v.Δ r (shrink_eq (ball n) r)
  have hsmall : (shrink (ball n) r).val ≤ R.val/2 := by
    rw [div_eq_mul_inv] at ht
    exact ht.le
  have hu : v.a + 2*((n:ℝ)+1)/(width r:ℝ) < v.u := by
    have ha : 0 < R.val := R.property
    exact (add_lt_add_right ht _).trans (by linarith only [ha,v.margin])
  obtain ⟨J,hj,hi,hc,hw,he⟩ := Packet.tree x.fixed x.homogeneous x.interior v.conformal v.actual t
  obtain ⟨T,hT,hz,hB,hP,hR⟩ := Overlap.total J hj hi x.homogeneous v.conformal
    hw hc ⟨v.actual.room,hu,v.narrow⟩ f
  have hF : Report v.μ v.W ((x.step^(t+1)) F) (Annulus.tiled r X) T := by
    rw [Base.step,he F,hx]
    exact hR
  obtain ⟨D,hD,hN,hE⟩ := v.projected (h.power (t+1)).invariant hF (hX.tiled r) hT hz hB
  obtain ⟨Z,hZ⟩ := hX.predict v.μ hsmall
  obtain ⟨U,hU,hC,hQ⟩ := v.correction hX hZ r
  obtain ⟨Y,hY,hy⟩ := hZ.local.track v.μ v.Δ v.wide
  subst Z
  refine ⟨Y,D+U,hy,hZ,hQ _ _ ⟨hD,hE⟩,fun p hp => ?_⟩
  have hp' : 0 < p := by omega
  have hl := v.price f r p hp'
  rw [← hx] at hl hP
  refine ⟨(hZ.bound hX hp').trans hl,(variation_cost hD hU hp).trans ?_⟩
  refine (add_le_add ((hN p hp').trans (hP p hp')) ((hC p hp').trans
    (mul_le_mul_of_nonneg_left hl (by positivity)))).trans_eq ?_
  ring

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
