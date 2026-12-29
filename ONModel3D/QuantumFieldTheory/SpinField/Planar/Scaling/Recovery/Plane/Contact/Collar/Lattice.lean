module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Definition
import Mathlib.Tactic.FinCases

/-! The same inward and outward comparisons hold for all six collar
records on the original plane, even with moving sample positions and
arbitrary choices of sites on the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Critical Filter Metric Set Scaling UniqueCFT.Entropy
open Footprint (planeLift)
open scoped Topology

/-- The outer windows, the two rings, their union, and the exterior. -/
def collarRegion (S T : Finset ℂ) (r q : ℝ) : Fin 6 → ℝ → Set ℂ :=
  let U (t : ℝ) := collarOuter S r t \ collarInner S r t
  let V (t : ℝ) := collarOuter T q t \ collarInner T q t
  ![collarOuter S r,collarOuter T q,U,V,fun t => U t ∪ V t,
    fun t => (collarInner S r t ∪ collarInner T q t)ᶜ]

theorem collarRegion_open (S T : Finset ℂ) (r q : ℝ) (i : Fin 6) (t : ℝ) :
    IsOpen (collarRegion S T r q i t) := by
  fin_cases i
  · exact collarOuter_isOpen S r t
  · exact collarOuter_isOpen T q t
  · exact collarRing_isOpen S r t
  · exact collarRing_isOpen T q t
  · exact (collarRing_isOpen S r t).union (collarRing_isOpen T q t)
  · exact collarExterior_isOpen S T r q t

theorem collarRegion_buffer (S T : Finset ℂ) {r q s t : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hst : s < t) :
    ∃ d > 0, ∀ i : Fin 6, thickening d (collarRegion S T r q i s) ⊆ collarRegion S T r q i t := by
  obtain ⟨d,hd,h₀,h₁,h₂,h₃,h₄,h₅⟩ := collar_regions_separated S T hr hq hst
  refine ⟨d,hd,fun i => ?_⟩
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

/-- Physical position of a site of the original time-zero plane. -/
def planePosition (a : Spacing) (x : Sweep.Site) : ℂ :=
  ⟨a.val * x 0,a.val * x 1⟩

theorem location_place (a : Spacing) (x : Sweep.Site) :
    location a (Equator.Plane.place x) = planeLift (planePosition a x) := by
  funext i
  fin_cases i <;> simp [location,Equator.Plane.place,planeLift,planePosition]

variable {S T : Finset ℂ} {r q s t u : ℝ} {a : ℕ → Spacing} {e : ℕ → ℝ}
    {p : ℕ → Sweep.Site → ℂ} {A : Fin 6 → ℕ → Set Sweep.Site}

/-- Any rule that reads all strictly interior sites and may read the
boundary of each region has the same comparisons at nearby parameters. -/
theorem eventually_collar_bracket (hr : 0 < r) (hq : 0 < q) (hs : s < t) (hu : t < u)
    (he : Tendsto e atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, ∀ x, dist (p n x) (planePosition (a n) x) ≤ e n)
    (hA : ∀ᶠ n in atTop, ∀ i : Fin 6,
      p n ⁻¹' collarRegion S T r q i t ⊆ A i n ∧ A i n ⊆ p n ⁻¹' closure (collarRegion S T r q i t)) :
    ∀ᶠ n in atTop, ∀ i : Fin 6,
      planePosition (a n) ⁻¹' collarRegion S T r q i s ⊆ A i n ∧
      A i n ⊆ planePosition (a n) ⁻¹' collarRegion S T r q i u := by
  obtain ⟨d₁,hd₁,h₁⟩ := collarRegion_buffer S T hr hq hs
  obtain ⟨d₂,hd₂,h₂⟩ := collarRegion_buffer S T hr hq hu
  filter_upwards [he.eventually_lt_const hd₁,he.eventually_lt_const hd₂,hp,hA] with n hn₁ hn₂ hpn hAn
  intro i
  refine ⟨fun x hx => (hAn i).1 (h₁ i ?_),fun x hx => h₂ i ?_⟩
  · exact mem_thickening_iff.mpr ⟨planePosition (a n) x,hx,(hpn x).trans_lt hn₁⟩
  rw [← thickening_closure]
  exact mem_thickening_iff.mpr ⟨p n x,(hAn i).2 hx,
    by rw [dist_comm]; exact (hpn x).trans_lt hn₂⟩

theorem eventually_collar_information (hr : 0 < r) (hq : 0 < q) (hs : s < t) (hu : t < u)
    (he : Tendsto e atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, ∀ x, dist (p n x) (planePosition (a n) x) ≤ e n)
    (hA : ∀ᶠ n in atTop, ∀ i : Fin 6,
      p n ⁻¹' collarRegion S T r q i t ⊆ A i n ∧ A i n ⊆ p n ⁻¹' closure (collarRegion S T r q i t)) :
    ∀ᶠ n in atTop, ∀ i : Fin 6,
      Cell.information (Equator.Plane.place '' (planePosition (a n) ⁻¹' collarRegion S T r q i s)) ≤
        Cell.information (Equator.Plane.place '' A i n) ∧
      Cell.information (Equator.Plane.place '' A i n) ≤
        Cell.information (Equator.Plane.place '' (planePosition (a n) ⁻¹' collarRegion S T r q i u)) := by
  refine (eventually_collar_bracket hr hq hs hu he hp hA).mono fun n hn i => ?_
  simp only [Cell.information_eq]
  exact ⟨StatisticalMechanics.CenterPlane.observed_mono (image_mono (hn i).1),
    StatisticalMechanics.CenterPlane.observed_mono (image_mono (hn i).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
