module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Table
import Mathlib.Tactic.Linarith

/-! The pole contains two ordinary information terms and one
conditional term. The ordinary terms are genuine finite integrals.
A uniform bound on the conditional term ensures integrability of the
weighted pole. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter MeasureTheory Set Metric
open Loop (patch Weight)
open Loop.Ratio (radius)
open Physical (north south core hull poleValue arc_nested)
open UniqueCFT.Entropy.Sweep (PlanarLocal magnify)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Pointwise ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {M : Set ℂ → VonNeumannAlgebra H} {K b ε : ℝ} {z : ℝ × ℝ}

theorem Estimates.gap (h : Estimates x M K b ε) (hx : ‖x‖ = 1) (hm : PlanarLocal M)
    (hb : 0 < b) {A B : Set ℂ} (ha : IsOpen A) (ho : IsOpen B) (hg : Gap K b A B) :
    FiniteInfo x (M A) (M B) ∧ mutualInfo x (M A) (M B) ≤ ε :=
  (h.ordinary ha ho hg).finite hx (hm.locality (hg.disjoint hb))
    (hm.matrix _ ha (isBounded_iff_forall_norm_le.mpr ⟨K,hg.near⟩))

theorem Estimates.quarter (h : Estimates x M K b ε) (hx : ‖x‖ = 1) (hm : PlanarLocal M)
    (hz : z ∈ patch) (hk : 48 ≤ K) (hb : 0 < b) (hb' : b ≤ 1/200) :
    FiniteInfo x (placed M (orbit z) (north (radius z))) (placed M (orbit z) (south (radius z))) ∧
    mutualInfo x (placed M (orbit z) (north (radius z))) (placed M (orbit z) (south (radius z))) ≤ ε := by
  have hn : IsOpen (north (radius z)) := (arc_nested ..).opened (ratio_mem hz)
  have hs : IsOpen (south (radius z)) := (arc_nested ..).opened (ratio_mem hz)
  exact h.gap hx hm hb (hn.smul₀ (orbit_pos hz).ne') (hs.smul₀ (orbit_pos hz).ne')
    (quarter_gap hz hk hb')

theorem Estimates.ring (h : Estimates x M K b ε) (hx : ‖x‖ = 1) (hm : PlanarLocal M)
    (hz : z ∈ patch) (hk : 48 ≤ K) (hb : 0 < b) (hb' : b ≤ 1/200)
    (he : (M (magnify (orbit z) (hull (radius z)))).commutant =
      M (closure (magnify (orbit z) (hull (radius z))))ᶜ) :
    FiniteInfo x (placed M (orbit z) (core (radius z)))
      (placed M (orbit z) (hull (radius z))).commutant ∧
    mutualInfo x (placed M (orbit z) (core (radius z)))
      (placed M (orbit z) (hull (radius z))).commutant ≤ ε := by
  have ho : IsOpen (core (radius z)) := isOpen_ball
  simp only [placed,he]
  exact h.gap hx hm hb (ho.smul₀ (orbit_pos hz).ne') isClosed_closure.isOpen_compl
    (ring_gap hz hk hb')

theorem Estimates.pole_bound (h : Estimates x M K b ε) (hx : ‖x‖ = 1) (hm : PlanarLocal M)
    (hz : z ∈ patch) (hk : 48 ≤ K) (hb : 0 < b) (hb' : b ≤ 1/200)
    (he : (M (magnify (orbit z) (hull (radius z)))).commutant =
      M (closure (magnify (orbit z) (hull (radius z))))ᶜ) {C : ℝ}
    (hc : (info x (placed M (orbit z)) (Physical.outer (radius z))
      (Physical.inner (radius z))).toReal ≤ C) :
    |poleValue x (placed M (orbit z)) (radius z)| ≤ ε + ε + C := by
  let Q := placed M (orbit z)
  let r := radius z
  have hn := mutual_nonneg hx (Q (north r)) (Q (south r))
  have hr := mutual_nonneg hx (Q (core r)) (Q (hull r)).commutant
  have hd : 0 ≤ (info x Q (Physical.outer r) (Physical.inner r)).toReal := ENNReal.toReal_nonneg
  change |mutualInfo x (Q (north r)) (Q (south r)) +
    mutualInfo x (Q (core r)) (Q (hull r)).commutant -
    (info x Q (Physical.outer r) (Physical.inner r)).toReal| ≤ _
  have h₁ := (h.quarter hx hm hz hk hb hb').2
  have h₂ := (h.ring hx hm hz hk hb hb' he).2
  dsimp only [Q,r] at hn hr hd ⊢
  apply abs_le.mpr
  constructor <;> linarith only [hn,hr,h₁,h₂,hd,hc]

theorem Estimates.pole_integrable [TopologicalSpace.SeparableSpace H] {η : ℝ × ℝ → ℝ}
    (h : Estimates x M K b ε) (hx : ‖x‖ = 1) (hm : Seamless M)
    (hw : Weight η) (hη : tsupport η ⊆ patch)
    (hk : 48 ≤ K) (hb : 0 < b) (hb' : b ≤ 1/200)
    (he : ∀ᵐ z : ℝ × ℝ, z ∈ patch →
      (M (magnify (orbit z) (hull (radius z)))).commutant =
      M (closure (magnify (orbit z) (hull (radius z))))ᶜ) {C : ℝ}
    (hc : ∀ᵐ z : ℝ × ℝ, z ∈ patch →
      (info x (placed M (orbit z)) (Physical.outer (radius z))
        (Physical.inner (radius z))).toReal ≤ C) :
    Integrable fun z => η z * poleValue x (placed M (orbit z)) (radius z) := by
  refine Read.weighted hw hη (Read.measurable_pole hx hm) (C := ε + ε + C) ?_
  filter_upwards [he,hc] with z hz ho hp
  exact h.pole_bound hx hm.planar hp hk hb hb' (hz hp) (ho hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
