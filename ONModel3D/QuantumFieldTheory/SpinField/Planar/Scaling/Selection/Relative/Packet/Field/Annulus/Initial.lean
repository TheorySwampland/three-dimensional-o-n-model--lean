module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree
import Mathlib.Tactic.Linarith

/-! Start annular propagation once the fine cylinder has a
fixed positive clearance inside the selected cell. Compression
combines all private layers up to this depth into one channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model

open Critical MeasureTheory Reference Meet.Reading
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedLaw)
open Recovery.Layer.Band.Tree (extent)
open Meet.Restart.Layer (advance)
open Annulus (Local Prediction High shrink shrink_eq Track variation_cost)

variable {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (v : Model Q Δ m A) {n t : ℕ}

def ball (n : ℕ) : Spacing :=
  ⟨2*((n:ℝ)+1),show 0 < 2*((n:ℝ)+1) by positivity⟩

theorem cylinder (f : (↥(box n) → A) → ℝ) : Local (ball n) (mean v.W n f) :=
  ⟨mean_ball v.actual.inside v.actual.narrow n f,⟨_,abs_mean_le v.W n f⟩⟩

abbrev power (k : ℕ) := advance v.homogeneous v.estimates ^ k

theorem price (f : (↥(box n) → A) → ℝ) (r p : ℕ) (hp : 0 < p) :
    lpNorm (mean v.W n f ∘ Sensor.D Δ r) p (normalizedLaw Q).toMeasure ≤
      lpNorm ((Hilbert.tests v.q).expand (box n) f) p v.q.toMeasure := by
  refine le_trans (le_of_eq ?_) (mean_norm v.actual.draw hp n f)
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (mean_mem v.W n f (normalizedLaw Q) p).aestronglyMeasurable
    (Sensor.preserving v.system.normalized r))

theorem initial (x : v.U.Sym v.fixed) (f : (↥(box n) → A) → ℝ)
    (hx : (v.U.I v.fixed x).val = (Hilbert.tests v.q).expand (box n) f)
    (hf : High v.system (v.cylinder f))
    (ht : 2*((n:ℝ)+1)/(width (extent m t):ℝ) < v.radius.val/2) :
    let F := v.U.I v.fixed x
    let r := extent m t
    ∃ (Y : ℕ → Field 2 → ℝ) (V : Field 2 → A → ℝ)
      (hy : Track (normalizedLaw Q) Δ v.radius m Y), High v.system hy.first ∧
      v.Stage r (Y 0) ((v.power (t+1)) F).val V ∧
      ∀ p : ℕ, 2 ≤ p →
        lpNorm (Y 0) p (normalizedLaw Q).toMeasure ≤ lpNorm F.val p v.q.toMeasure ∧
        lpNorm (Variation V) p (normalizedLaw Q).toMeasure ≤
          6*(width r:ℝ)^3 * lpNorm F.val p v.q.toMeasure := by
  intro F r
  let X := mean v.W n f ∘ Sensor.D Δ r
  have hX : Local (shrink (ball n) r) X :=
    (v.cylinder f).scale Δ r (shrink_eq (ball n) r)
  have hsmall : (shrink (ball n) r).val ≤ v.radius.val/2 := by
    rw [div_eq_mul_inv] at ht
    exact ht.le
  have hu : v.a + 2*((n:ℝ)+1)/(width r:ℝ) < v.u := by
    have ha : 0 < v.radius.val := v.radius.property
    exact (add_lt_add_right ht _).trans (by linarith only [ha,v.margin])
  obtain ⟨J,hj,hi,hc,hw,he⟩ := tree v.fixed v.estimates v.homogeneous v.interior
    v.system.normalized v.actual t
  obtain ⟨T,hT,hz,hB,hP,hR⟩ := Overlap.total J hj hi v.homogeneous v.system.normalized
    hw hc ⟨v.actual.room,hu,v.narrow⟩ f
  have hF : Report (normalizedLaw Q) v.W ((v.power (t+1)) F).val (Annulus.tiled r X) T := by
    rw [power,he,show F.val = _ from hx]
    exact hR
  let y := (v.U.reduced v.homogeneous v.estimates ^ (t+1)) x
  have hI : v.U.I v.fixed y = v.power (t+1) F :=
    v.U.reduced_power v.estimates v.homogeneous _ _
  rw [← hI] at hF
  obtain ⟨D,hD,hN,hE⟩ := v.projected y hF (hX.tiled r) hT hz hB
  rw [hI] at hE
  obtain ⟨Z,hZ⟩ := hX.predict (normalizedLaw Q) hsmall
  obtain ⟨U,hU,hC,hQ⟩ := v.correction hX hZ r
  obtain ⟨Y,hY,hy⟩ := hZ.local.track (normalizedLaw Q) Δ v.wide
  have hH : High v.system hX := by
    unfold High
    rw [show hX.read v.system = _ from (v.cylinder f).read_scale v.system r (shrink_eq (ball n) r)]
    exact hf
  subst Z
  refine ⟨Y,D+U,hy,hH.predict (v.separated _) (hsmall.trans (half_le_self v.radius.property.le)) hZ,
    hQ _ _ ⟨hD,hE⟩,fun p hp => ?_⟩
  have hp' : 0 < p := by omega
  have hl := v.price f r p hp'
  rw [← show F.val = _ from hx] at hl hP
  refine ⟨(hZ.bound hX hp').trans hl,(variation_cost hD hU hp).trans ?_⟩
  refine (add_le_add ((hN p hp').trans (hP p hp')) ((hC p hp').trans
    (mul_le_mul_of_nonneg_left hl (by positivity)))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model
end
