module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Chain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The coefficients read the environment near the source only, so together with their
derivatives they are weights for the transport identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Span (sway)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (neighborhood_box)
open scoped ENNReal

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L R : ℕ}
  {S : Finset Site}

theorem raised_congr {Λ : Finset Site} {η ζ : SpinConfiguration N}
    (h : ∀ x ∈ (neighborhood Λ : Set Site), η x = ζ x) (v : SpinSpace N) {z : Site}
    (hz : z ∈ neighborhood Λ) :
    Span.raised β Λ (amplitude v η) z = Span.raised β Λ (amplitude v ζ) z := by
  have h2 := Cut.Slope.dependsOn_single β 0 Λ v (Frozen.continuous_sign z) h
  rw [Span.raised_eq, Span.raised_eq]
  refine congrArg₂ (· * ·) ?_ h2
  rw [amplitude, amplitude, h z hz]

theorem box_subset_zone (L R : ℕ) : box (L * R) ⊆ zone L R := fun x hx => by
  rw [zone, Pressure.box_mem_iff]
  rw [Pressure.box_mem_iff] at hx
  intro j
  have := hx j
  push_cast at this ⊢
  constructor <;> nlinarith [this.1, this.2]

theorem window_subset_zone (hL : 1 ≤ L) (hR : Span.reach n ≤ R) {x : Site} (hx : x ∈ box (L * R)) :
    move x (box (Span.reach n)) ⊆ zone L R := fun y hy => by
  rw [Geometry.mem_move_box] at hy
  rw [zone, Pressure.box_mem_iff]
  rw [Pressure.box_mem_iff] at hx
  intro j
  have h4 := abs_le.mp (hy j)
  have h5 := hx j
  have h6 : (Span.reach n : ℤ) ≤ (L * R : ℕ) := by
    exact_mod_cast hR.trans (Nat.le_mul_of_pos_left R hL)
  push_cast at h4 h5 h6 ⊢
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

theorem lead_congr (hn : 1 ≤ n) (hL : 1 ≤ L) (hR : Span.reach n ≤ R) (g : Site → ℝ) :
    DependsOn (lead β E n c d₀ L R) (reading L R : Set Site) ∧
      DependsOn (offset β E n c d₀ L R g) (reading L R : Set Site) := by
  have hm (w : Site → ℝ) {η ζ : SpinConfiguration N} (h : ∀ x ∈ (reading L R : Set Site), η x = ζ x) :
      mass β E L R w η = mass β E L R w ζ := by
    refine congrArg (· / _) (Finset.sum_congr rfl fun x hx => ?_)
    rw [raised_congr h E.p (subset_neighborhood _ (box_subset_zone L R hx))]
  have hl {η ζ : SpinConfiguration N} (h : ∀ x ∈ (reading L R : Set Site), η x = ζ x) :
      load β E n L R η = load β E n L R ζ := by
    refine congrArg (· / _) (Finset.sum_congr rfl fun x hx => ?_)
    have h1 (v : SpinSpace N) (z) (hz : z ∈ (move x (box (Span.reach n)) : Set Site)) :=
      raised_congr (β := β) h v (subset_neighborhood _ (window_subset_zone hL hR hx hz))
    rw [Span.raisedCost, Span.raisedCost, Span.weight_eq, Span.weight_eq,
      (Span.surplus_shape hn x).congr (h1 E.p) (h1 E.q)]
  have h1 : DependsOn (lead β E n c d₀ L R) (reading L R : Set Site) := fun η ζ h => by
    rw [lead, lead, hm 1 h, hl h]
  exact ⟨h1, fun η ζ h => by rw [offset, offset, h1 h, hm g h, hm 1 h]⟩

/-- A family of derivatives at the sites which a function reads. -/
theorem Sloped.of_steep {κ : SpinConfiguration N → ℝ} {b : ℝ} (hS : S.Nonempty) (hm : Measurable κ)
    (h1 : ∀ η, |κ η| ≤ 1) (hd : DependsOn κ (S : Set Site)) (h : ∀ k ∈ S, ∃ D, Steep E ν S k κ D b) :
    ∃ K, Sloped E S κ K ∧ ∀ k ∈ S,
      eLpNorm (fun η => sway E k η * K k η) low (shade E ν).toMeasure ≤ ENNReal.ofReal b := by
  choose! K hK using h
  let K' (k : Site) : SpinConfiguration N → ℝ := if k ∈ S then K k else 0
  have e (k) (hk : k ∈ S) : K' k = K k := ite_eq_left hk
  have e' (k) (hk : k ∉ S) : K' k = 0 := ite_eq_right hk
  obtain ⟨k₀, hk₀⟩ := hS
  refine ⟨K', ⟨hm, h1, hd, (hK k₀ hk₀).continuous, fun k => ?_, fun k hk η => by rw [e' k hk]; rfl,
    fun k η hη => ?_⟩, fun k hk => by rw [e k hk]; exact (hK k hk).norm⟩
  · by_cases hk : k ∈ S
    · rw [e k hk]
      exact (hK k hk).continuous_deriv
    · rw [e' k hk]
      exact continuousOn_const
  · by_cases hk : k ∈ S
    · rw [e k hk]
      exact (hK k hk).deriv η hη
    · have h2 (θ : ℝ) : κ (swirlAt E k θ η) = κ η := hd fun x hx =>
        Function.update_of_ne (fun h : x = k => hk (h ▸ Finset.mem_coe.mp hx)) _ _
      simp only [h2, e' k hk]
      exact hasDerivAt_const _ _

theorem card_reading_le (L : ℕ) (hR : 1 ≤ R) :
    ((reading L R).card : ℝ) ≤ (4 * L + 3) ^ 3 * (R:ℝ) ^ 3 := by
  have h1 : (reading L R).card ≤ (box (2 * (L * R) + 1)).card :=
    Finset.card_le_card (neighborhood_box _)
  rw [Pressure.box_card] at h1
  have h2 : ((reading L R).card : ℝ) ≤ (2 * (2 * (L * R) + 1) + 1) ^ 3 := by exact_mod_cast h1
  refine h2.trans ?_
  rw [← mul_pow]
  have h3 : (1:ℝ) ≤ R := by exact_mod_cast hR
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  linarith

theorem reading_nonempty (L R : ℕ) : (reading L R).Nonempty :=
  ⟨0, subset_neighborhood _ ((Pressure.box_mem_iff _ _).mpr fun j => by
    constructor <;> simp <;> positivity)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
