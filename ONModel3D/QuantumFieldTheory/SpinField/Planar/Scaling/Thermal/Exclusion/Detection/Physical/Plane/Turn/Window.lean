module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Exchange.Strip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Result
import Mathlib.Tactic.FinCases

/-! Choose a square and its ring with a common regular parameter.
The outer square can be arbitrarily large relative to its hole.
Both angular projections act strongly on the turned coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory Critical Uniqueness StatisticalMechanics
open Stiffness.Markov (reindex reindex_symm)
open NonGaussian (betaChi)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving)
open Wall (vacuum)
open Wall.Separation (Window)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Plane (Realization Transports)
open Recovery.Strong.Mesh (field)
open Collar (Sample Reads Near Forecast score table)
open scoped Topology BoundedContinuousFunction

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t c : ℝ} {b : ℕ → ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {U : Ultrafilter ι} {j : ι → ℕ}
    {D : ℕ → Set Site} {R : ι → Set Site} {τ : Field 2 ≃ᵐ Field 2}
    {F : Field 2 →ᵇ ℝ}
open Recovery.Plane.Contact (collarInner collarOuter collarRegion exceptional planePosition)
open Recovery.Plane.Footprint (J J_le)
open Equator.Loop.Time

variable {w s : ℝ}

def outsideRadius (w s : ℝ) := (3/2+s/4)*w
def insideRadius (w s : ℝ) := (3/2-s/4)*w

def sectionAt (w s : ℝ) (i : Fin 6) : Set ℂ := collarRegion {0} ∅ w w i s

def Regular (Q : FieldLaw 2) (w s : ℝ) : Prop :=
  ∀ i : Fin 6, s ∉ exceptional Q (collarRegion {0} ∅ w w i)

theorem exists_regular (Q : FieldLaw 2) (hw : 0 < w) {d e : ℝ} (hde : d < e) :
    ∃ s ∈ Set.Ioo d e, Regular Q w s := by
  obtain ⟨s,hs,h₀,h₁,h₂,h₃,h₄,h₅⟩ :=
    Recovery.Plane.Contact.exists_collar_parameter Q
      (Recovery.Plane.Contact.collarInner_antitone {0} hw.le)
      (Recovery.Plane.Contact.collarInner_antitone ∅ hw.le)
      (Recovery.Plane.Contact.collarOuter_monotone {0} hw.le)
      (Recovery.Plane.Contact.collarOuter_monotone ∅ hw.le) hde
  refine ⟨s,hs,?_⟩
  intro i
  fin_cases i
  exacts [h₀,h₁,h₂,h₃,h₄,h₅]

theorem parameter (Q : FieldLaw 2) (hw : 0 < w) {e : ℝ} (he : 0 < e) :
    ∃ s ∈ Set.Ioo (5:ℝ) 6, Regular Q w s ∧ 0 < insideRadius w s ∧ insideRadius w s < e ∧
      2*w < outsideRadius w s ∧ outsideRadius w s < 3*w := by
  have hh : max 5 (6 - 4*e/w) < 6 := max_lt (by norm_num)
    (sub_lt_self _ (by positivity))
  obtain ⟨s,⟨h₁,h₂⟩,hs⟩ := exists_regular Q hw hh
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₁
  have ht := (lt_div_iff₀ hw).mp (show 6-s < 4*e/w by linarith only [h₄])
  refine ⟨s,⟨h₃,h₂⟩,hs,?_⟩
  unfold insideRadius outsideRadius
  constructor
  · exact mul_pos (by linarith) hw
  exact ⟨by linarith only [ht],mul_lt_mul_of_pos_right (by linarith) hw,
    mul_lt_mul_of_pos_right (by linarith) hw⟩

def sites (h : Realizes ν S p u Q) (X : Set ℂ) (n : ℕ) : Set Site :=
  Equator.Plane.place '' (planePosition (Window.mesh h n) ⁻¹' X)

theorem expands (r : Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    Recovery.Plane.Contact.Interior.Expands (a := Window.mesh h) (z := probeUnit ν S p) (F := S) r := by
  let d := fun n => Real.log (u n : ℝ)
  have ht : Tendsto d atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop)
  have he (n) : (Window.mesh h n).val = (Real.exp (d n))⁻¹ := by
    unfold d
    rw [Real.exp_log (Nat.cast_pos.mpr (h.pos n))]
    rfl
  have ha : Vanishing (Window.mesh h) := vanishing_reciprocal h.strict h.pos
  let W := (atTop : Filter ℕ).curry (atTop : Filter ℕ)
  have : W.NeBot := by
    constructor
    intro he
    have hx : ∀ᶠ _ in W, False := by simp [he]
    exact ((eventually_curry_iff.mp hx).exists.choose_spec).exists.choose_spec
  have hW := Ultrafilter.of_le W
  exact Recovery.Plane.Sheet.Exchange.expands_of_strip r hν hS ha h.limit.1 hQ hW ht he
    (fun _ hi => Light.Slab.Band.estimate.strip hν hW (ht.mono_left hi))

theorem Regular.transport (hs : Regular Q w s) (hw : 0 < w)
    (r : Sample h ρ π G) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (i : Fin 6) :
    Transports ρ ν.toMeasure Q π G
      (fun n => Cell.information (sites h (sectionAt w s i) n)) (J Q (sectionAt w s i)) := by
  have ha : Vanishing (Window.mesh h) := vanishing_reciprocal h.strict h.pos
  exact Equator.Contact.Outer.buffered_transport r hν hS ha h.limit.1 hQ hw hw
    (e := fun _ => 0) (p := fun n => planePosition (Window.mesh h n))
    (A := fun i n => planePosition (Window.mesh h n) ⁻¹' sectionAt w s i)
    tendsto_const_nhds (.of_forall fun _ _ => by simp)
    (.of_forall fun _ _ => ⟨Set.Subset.rfl,Set.preimage_mono subset_closure⟩) hs
    (fun _ ho => Recovery.Plane.Contact.interior r (expands r hν hS hQ) ho)
    (Recovery.Plane.Footprint.Exterior.collar r hν hS ha h.limit.1 hQ {0} ∅ hw hw) i

theorem Regular.forecast (hs : Regular Q w s) (hw : 0 < w)
    (r : Sample h ρ π G) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (U : Filter ι) atTop)
    (hb : Tendsto (fun n => (Window.mesh h n).val * (b n : ℝ)) atTop (𝓝 c))
    (i : Fin 6) (hk : Near h U j K (patch b (sites h (sectionAt w s i)) ∘ j)) (hK : IsCompact K)
    (ho : IsOpen V) (hv : K ⊆ V) (ha : ∀ x ∈ V, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t)
    (hr : ∀ᶠ i in (U : Filter ι), table h V (j i) ⊆ R i) :
    Forecast h U j t (patch b (sites h (sectionAt w s i)) ∘ j) R := by
  obtain ⟨_,r'⟩ := coupling r hν hS hb
  exact Turn.forecast (J := ⟨_,J_le Q (sectionAt w s i)⟩) r r' hν hS hQ hj
    (hs.transport hw r' hν hS hQ i) hk hK ho hv ha hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
