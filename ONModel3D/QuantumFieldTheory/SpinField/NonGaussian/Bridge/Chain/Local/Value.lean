module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Field

/-! The readings of legs, arms, crossed marks and pairs of arms in the common scaling limit. They are defined on distinct points near the origin and vanish elsewhere. Measurability, continuity, symmetry and translation follow from the words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label)
open Harmonic.Pair (profile)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b : Point 2 → ℝ} {x y z : Point 2}

/-- The profile of a pair of opposite doubles. -/
abbrev ringValue (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) : Point 2 → ℝ :=
  profile ν (U:Filter ι) v .double

/-- Two legs ending at x. -/
def legsValue (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (a b : Point 2 → ℝ)
    (x : Point 2) : ℝ := gaze ν U v ![a,b] crossLabel fun _ => x

/-- The connected word of one crossed mark. -/
def crossValue (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (a b : Point 2 → ℝ)
    (x y : Point 2) : ℝ :=
  gaze ν U v ![a,b] crossLabels ![x,y]-ringValue ν U v (y-x)*pairing ν (U:Filter ι) v a b

/-- The connected word of two arms. -/
def bothValue (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (a b : Point 2 → ℝ)
    (x y z : Point 2) : ℝ :=
  gaze ν U v ![a,b] bothLabels ![x,y,z]-ringValue ν U v (y-x)*legsValue ν U v a b z -
    ringValue ν U v (z-x)*legsValue ν U v a b y

/-- The readings in the common scaling limit near the origin. -/
def limitField (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (t : ℝ) : Field where
  A b := {x | ‖x‖ < t}.indicator fun x => gaze ν U v (fun _ : Unit => b) armLabel fun _ => x
  J a b := {x | ‖x‖ < t}.indicator fun x => legsValue ν U v a b x/2
  w b x y := {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2}.indicator
    (fun p => gaze ν U v (fun _ : Unit => b) armLabels ![p.1,p.2]/2) (x,y)
  n a b x y := {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2}.indicator
    (fun p => crossValue ν U v a b p.1 p.2/4) (x,y)
  s a b x y z := {p : Point 2 × Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧
    p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}.indicator (fun p => bothValue ν U v a b p.1 p.2.1 p.2.2/16) (x,y,z)

theorem two_open : IsOpen {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} :=
  (isOpen_lt continuous_fst.norm continuous_const).inter ((isOpen_lt continuous_snd.norm continuous_const).inter
    (isOpen_ne_fun continuous_fst continuous_snd))

theorem three_open : IsOpen {p : Point 2 × Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} := by
  have c₁ : Continuous fun p : Point 2 × Point 2 × Point 2 => p.2.1 := continuous_fst.comp continuous_snd
  have c₂ : Continuous fun p : Point 2 × Point 2 × Point 2 => p.2.2 := continuous_snd.comp continuous_snd
  exact (isOpen_lt continuous_fst.norm continuous_const).inter ((isOpen_lt c₁.norm continuous_const).inter
    ((isOpen_lt c₂.norm continuous_const).inter ((isOpen_ne_fun continuous_fst c₁).inter
      ((isOpen_ne_fun continuous_fst c₂).inter (isOpen_ne_fun c₁ c₂)))))

theorem spots_one (hx : ‖x‖ < t) : (fun _ : Unit => x) ∈ spots Unit t := ⟨fun _ => hx,fun _ _ _ => rfl⟩

theorem spots_two (hx : ‖x‖ < t) (hy : ‖y‖ < t) (h : x ≠ y) : ![x,y] ∈ spots (Fin 2) t := by
  refine ⟨fun j => by fin_cases j; exacts [hx,hy],fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij h.symm
  · rfl

theorem spots_three (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hz : ‖z‖ < t) (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    ![x,y,z] ∈ spots (Fin 3) t := by
  refine ⟨fun j => by fin_cases j; exacts [hx,hy,hz],fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h₁
  · exact absurd hij h₂
  · exact absurd hij h₁.symm
  · rfl
  · exact absurd hij h₃
  · exact absurd hij h₂.symm
  · exact absurd hij h₃.symm
  · rfl

variable (W : World ν η U v)
include W

theorem ring_continuous : ContinuousOn (ringValue ν U v) {x | x ≠ 0} := Harmonic.Pair.continuous W.joint .double

theorem continuous_leg (hb : Leg t b) :
    ContinuousOn (fun x => gaze ν U v (fun _ : Unit => b) armLabel fun _ => x) {x | ‖x‖ < t} :=
  ((good_leg W hb).continuous W.joint.grows (spots_open _ _)).comp
    (continuous_pi fun _ => continuous_id).continuousOn fun _ hx => spots_one hx

theorem continuous_legs (ha : Leg t a) (hb : Leg t b) : ContinuousOn (legsValue ν U v a b) {x | ‖x‖ < t} :=
  ((good_legs W ha hb).continuous W.joint.grows (spots_open _ _)).comp
    (continuous_pi fun _ => continuous_id).continuousOn fun _ hx => spots_one hx

theorem continuous_arm (hb : Leg t b) : ContinuousOn (fun p : Point 2 × Point 2 =>
    gaze ν U v (fun _ : Unit => b) armLabels ![p.1,p.2]) {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} :=
  ((good_arm W hb).continuous W.joint.grows (spots_open _ _)).comp (continuous_pi fun j => by
    fin_cases j; exacts [continuous_fst,continuous_snd]).continuousOn fun _ hp => spots_two hp.1 hp.2.1 hp.2.2

theorem continuous_cross (ha : Leg t a) (hb : Leg t b) : ContinuousOn (fun p : Point 2 × Point 2 =>
    crossValue ν U v a b p.1 p.2) {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} := by
  have g : ContinuousOn (fun p : Point 2 × Point 2 => gaze ν U v ![a,b] crossLabels ![p.1,p.2])
      {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} :=
    ((good_cross W ha hb).continuous W.joint.grows (spots_open _ _)).comp (continuous_pi fun j => by
      fin_cases j; exacts [continuous_fst,continuous_snd]).continuousOn fun _ hp => spots_two hp.1 hp.2.1 hp.2.2
  refine g.sub (ContinuousOn.mul ?_ continuousOn_const)
  exact (ring_continuous W).comp (continuous_snd.sub continuous_fst).continuousOn
    fun p hp => sub_ne_zero.mpr hp.2.2.symm

theorem continuous_both (ha : Leg t a) (hb : Leg t b) : ContinuousOn (fun p : Point 2 × Point 2 × Point 2 =>
    bothValue ν U v a b p.1 p.2.1 p.2.2) {p | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧
      p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} := by
  have c₁ : Continuous fun p : Point 2 × Point 2 × Point 2 => p.2.1 := continuous_fst.comp continuous_snd
  have c₂ : Continuous fun p : Point 2 × Point 2 × Point 2 => p.2.2 := continuous_snd.comp continuous_snd
  have g : ContinuousOn (fun p : Point 2 × Point 2 × Point 2 => gaze ν U v ![a,b] bothLabels ![p.1,p.2.1,p.2.2])
      {p | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} :=
    ((good_both W ha hb).continuous W.joint.grows (spots_open _ _)).comp (continuous_pi fun j => by
      fin_cases j; exacts [continuous_fst,c₁,c₂]).continuousOn fun _ hp =>
        spots_three hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  refine (g.sub (ContinuousOn.mul ?_ ?_)).sub (ContinuousOn.mul ?_ ?_)
  · exact (ring_continuous W).comp (c₁.sub continuous_fst).continuousOn fun p hp => sub_ne_zero.mpr hp.2.2.2.1.symm
  · exact (continuous_legs W ha hb).comp c₂.continuousOn fun p hp => hp.2.2.1
  · exact (ring_continuous W).comp (c₂.sub continuous_fst).continuousOn fun p hp => sub_ne_zero.mpr hp.2.2.2.2.1.symm
  · exact (continuous_legs W ha hb).comp c₁.continuousOn fun p hp => hp.2.1

omit W in
theorem open_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {O : Set X} (hO : IsOpen O)
    {f : X → ℝ} (hf : ContinuousOn f O) : Measurable (O.indicator f) := by
  classical
  have h := hf.measurable_piecewise (g := 0) continuousOn_const hO.measurableSet
  rwa [piecewise_eq_indicator] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
