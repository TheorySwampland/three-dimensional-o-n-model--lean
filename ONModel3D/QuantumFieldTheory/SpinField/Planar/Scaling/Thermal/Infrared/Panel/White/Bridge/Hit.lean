module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Time
import Mathlib.Tactic.Positivity

/-! On the part of a depleted graph where all radii are intact, pay
for an ordinary hit in its own charge-two clock. The clock bound is
obtained before the rim restriction, so that both endpoints may be
arbitrary exterior sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Hit

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge (freeGraph pairResponse)
open Current.Twist.Row.Aperture
open Thermal.Length
open Thermal.Ring.Patch (inclusion)
open Record.Contact (around around_mem)
open Equator.Window.Bridge
open Equator.Window.Bridge.Transit (clear embedded pair_map)

variable {Λ S : Finset Site} {N t : ℕ} {z : Site} {q : ↥Λ → ℝ}

theorem budget (ht : Current.BoundedTwist) :
    ∃ K > (0:ℝ), ∀ b : Length.Band, ∀ i : ℕ, (2:ℝ)^i * m b ≤ 1 →
      ∀ᶠ N in atTop, Infrared.Aperture.Clock.Budget b N i K := by
  obtain ⟨a⟩ := Infrared.Aperture.Mark.bounds ht
  have hg : Reheat.Growth a.η a.C⁻¹ a.C := by
    intro β hb r t hr hrt hmt
    obtain ⟨hl,hu,_⟩ := a.powers β hb r t hr hrt hmt
    have h := positive (in_band hb) r
    exact ⟨(le_div_iff₀ h).mp hl,(div_le_iff₀ h).mp hu⟩
  obtain ⟨_,_,_,hU,hs⟩ := Infrared.Aperture.Clock.squares a.hL a.hT a.roots
    a.density a.hc hg (inv_pos.mpr a.hC) a.hη a.hη'
  exact Infrared.Aperture.Clock.chain hU hs

theorem price (β : Length.Band) (he : Λ ⊆ box N) (hq : 0 ≤ q) (hu : q ≤ 1) (a b : ↥Λ) (hr : around z t ⊆ Λ) :
    Infrared.Aperture.Clock.pay β N (Function.extend (inclusion he) q 0) z t (inclusion he a) (inclusion he b) / 2 =
      ∑ j : ↥(around z t), pairResponse (freeGraph (in_band β.property).1.le Λ) q a b (inclusion hr j) / 2 := by
  have hv := Free.extend (inclusion he) q
  have hn := (hv.bounds hq hu).1
  rw [Infrared.Aperture.Clock.pay_eq (hr.trans he) hn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pair_map (embedded (in_band β.property).1.le he) hv]
  rfl

theorem hit (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : Length.Band) (i : ℕ), (2:ℝ)^i * m β ≤ 1 →
      ∀ {Λ : Finset Site} (q : ↥Λ → ℝ) (z : Site),
      0 ≤ q → q ≤ 1 → ∀ h : around z (10*2^i) ⊆ Λ,
      (∀ x : ↥Λ, x.val ∈ around z (10*2^i) → q x = 1) →
      ∀ a b : ↥Λ, a.val ∉ around z (10*2^i) → b.val ∉ around z (10*2^i) →
      (Arrival.visit (freeGraph (in_band β.property).1.le Λ) q a b
        (fun x => x.val ∈ around z (2^i))).toReal * Equator.Window.Bridge.Mesh.unit (XY.freeState β) (2^i) ≤
        K * ∑ j : ↥(around z (10*2^i)),
          pairResponse (freeGraph (in_band β.property).1.le Λ) q a b (inclusion h j) / 2 := by
  obtain ⟨K,hK,h⟩ := budget ht
  refine ⟨2*K,by positivity,?_⟩
  intro β i hi Λ q z hq hu hr hf a b ha hb
  obtain ⟨N,hN,he⟩ := ((h β i hi).and (eventually_subset_box Λ)).exists
  let Q := Function.extend (inclusion he) q 0
  have hc := clear he hq hu hr hf
  have hn := hN Q z hc (inclusion he a) (inclusion he b)
    (fun h => ha (around_mem.mpr (Critical.mem_box_norm.mp h)))
    (fun h => hb (around_mem.mpr (Critical.mem_box_norm.mp h)))
  have hv := (embedded (in_band β.property).1.le he).visit (Free.extend (inclusion he) q) a b
    (A := fun x => x.val ∈ around z (2^i)) (B := Arrival.cube z (2^i))
    (fun _ hx => Critical.mem_box_norm.mpr (around_mem.mp hx))
  have hs := ENNReal.toReal_mono (Arrival.visit_finite _ hc.nonneg) hv
  rw [Equator.Window.Bridge.Mesh.unit,Nat.cast_pow,Nat.cast_two,← price β he hq hu a b hr]
  refine (mul_le_mul_of_nonneg_right hs (Infrared.Aperture.Clock.clock_pos β i).le).trans (hn.trans_eq ?_)
  unfold Q
  ring

open NonGaussian.Bridge.Occupation (time time_measurable)
open NonGaussian.Relative (clock)

theorem spent_eq (β : Length.Band) (hq : 0 ≤ q) (hu : q ≤ 1) (a b : ↥Λ) (h : S ⊆ Λ)
    (hf : ∀ x : ↥Λ, x.val ∈ S → q x = 1) (f : Site → ↥Λ)
    (he : ∀ z ∈ S, (f z).val = z) :
    (∫ t, (clock f).spent S t ∂NonGaussian.Bridge.Marked.law (freeGraph (in_band β.property).1.le Λ) q a b) =
      ∑ j : ↥S, pairResponse (freeGraph (in_band β.property).1.le Λ) q a b (inclusion h j) / 2 := by
  have := NonGaussian.Bridge.Marked.law_finite (freeGraph (in_band β.property).1.le Λ) a b hq
  have hi (x : Site) (_ : x ∈ S) :
      Integrable (time (f x)) (NonGaussian.Bridge.Marked.law (freeGraph (in_band β.property).1.le Λ) q a b) := by
    refine Integrable.of_bound (time_measurable _).aestronglyMeasurable 1
      (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (NonGaussian.Bridge.Occupation.time_bound _ t).1]
    exact (NonGaussian.Bridge.Occupation.time_bound _ t).2
  simp only [NonGaussian.Relative.Clock.spent,clock]
  rw [integral_finsetSum _ hi,← Finset.sum_attach S,Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show f j.val = inclusion h j from Subtype.ext (he j.val j.property)]
  exact NonGaussian.Bridge.Marked.integral_time (freeGraph (in_band β.property).1.le Λ) hq hu a b _ (hf _ j.property)

theorem time_hit (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : Length.Band) (i : ℕ), (2:ℝ)^i * m β ≤ 1 →
      ∀ {Λ : Finset Site} (q : ↥Λ → ℝ) (z : Site),
      0 ≤ q → q ≤ 1 → (∀ x : ↥Λ, x.val ∈ around z (10*2^i) → q x = 1) →
      ∀ f : Site → ↥Λ, (∀ x ∈ around z (10*2^i), (f x).val = x) →
      ∀ a b : ↥Λ, a.val ∉ around z (10*2^i) → b.val ∉ around z (10*2^i) →
      (Arrival.visit (freeGraph (in_band β.property).1.le Λ) q a b
        (fun x => x.val ∈ around z (2^i))).toReal * Equator.Window.Bridge.Mesh.unit (XY.freeState β) (2^i) ≤
        K * ∫ t, (clock f).spent (around z (10*2^i)) t
          ∂NonGaussian.Bridge.Marked.law (freeGraph (in_band β.property).1.le Λ) q a b := by
  obtain ⟨K,hK,h⟩ := hit ht
  refine ⟨K,hK,?_⟩
  intro β i hi Λ q z hq hu hf f he a b ha hb
  have hs : around z (10*2^i) ⊆ Λ := fun x hx => he x hx ▸ (f x).property
  rw [spent_eq β hq hu a b hs hf f he]
  exact h β i hi q z hq hu hs hf a b ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Hit
