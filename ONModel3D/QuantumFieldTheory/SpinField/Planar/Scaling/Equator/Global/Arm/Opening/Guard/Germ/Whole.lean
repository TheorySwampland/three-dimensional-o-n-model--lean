module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Split
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Events on the two sides of a plane

The field has no information on a plane, so its readings are determined by the
two open sides. Events seen in bounded parts of the sides at a positive
distance from the plane form a generating family closed under intersection. A
thin reading integrates to zero over each of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical MeasureTheory Filter QFTInfra.Foundation
open Recovery.Strong.Magnetic (info info_le info_mono Window record evaluate)
open QFTInfra.WightmanAxiom (JointDistribution)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {Z : Field 2 → ℝ} {R : ℝ}

/-- A bounded part of the upper side at distance 1/(n+1) from the plane. -/
def upper (n : ℕ) : Set (Point 2) := {x | 1 / (n + 1 : ℝ) < x 1 ∧ |x 0| < n + 1}

/-- The corresponding part of the lower side. -/
def lower (n : ℕ) : Set (Point 2) := {x | x 1 < -(1 / (n + 1 : ℝ)) ∧ |x 0| < n + 1}

private theorem exhaust {K : Set (Point 2)} (hK : IsCompact K) {f : Point 2 → ℝ}
    (hf : Continuous f) (hp : ∀ x ∈ K, 0 < f x) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ K, 1 / (n + 1 : ℝ) < f x ∧ |x 0| < n + 1 := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨0, fun _ _ x hx => hx.elim⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hn hf.continuousOn
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hn (continuous_apply (0 : Fin 3)).abs.continuousOn
  obtain ⟨n₁, h₁⟩ := eventually_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat
    (𝕜 := ℝ)).eventually (gt_mem_nhds (hp y hy)))
  obtain ⟨n₂, h₂⟩ := exists_nat_ge |z 0|
  refine ⟨max n₁ n₂, fun n hn' x hx => ⟨(h₁ n (le_of_max_le_left hn')).trans_le (hmin hx), ?_⟩⟩
  have h₃ : |x 0| ≤ |z 0| := hmax hx
  have h₄ : (n₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_of_max_le_right hn')
  linarith only [h₂, h₃, h₄]

private theorem below {x : Point 2} (hx : x ∈ (closure (side 1))ᶜ) : 0 < -(x 1) := by
  by_contra h
  refine hx (mem_closure_of_tendsto (f := fun n : ℕ => x + ![0, 1 / (n + 1 : ℝ), 0]) (b := atTop)
    ?_ (.of_forall fun n => ?_))
  · refine tendsto_pi_nhds.mpr fun k => ?_
    have h₀ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (x 1)
    rw [add_zero] at h₀
    fin_cases k
    · simp
    · exact h₀
    · simp
  · have hp : 0 < 1 / (n + 1 : ℝ) := by positivity
    change 0 < x 1 + 1 / (n + 1 : ℝ)
    linarith only [h, hp]

/-- Events seen on both sides. -/
def events : Set (Set (Field 2)) := {s | ∃ (n : ℕ) (A B : Set (Field 2)),
  MeasurableSet[info (upper n)] A ∧ MeasurableSet[info (lower n)] B ∧ s = A ∩ B}

private theorem upper_mono {m n : ℕ} (h : m ≤ n) : upper m ⊆ upper n := fun x hx => by
  have h' : (m : ℝ) ≤ n := Nat.cast_le.mpr h
  exact ⟨(one_div_le_one_div_of_le (by positivity) (by linarith only [h'])).trans_lt hx.1,
    hx.2.trans_le (by linarith only [h'])⟩

private theorem lower_mono {m n : ℕ} (h : m ≤ n) : lower m ⊆ lower n := fun x hx => by
  have h' : (m : ℝ) ≤ n := Nat.cast_le.mpr h
  exact ⟨hx.1.trans_le (neg_le_neg (one_div_le_one_div_of_le (by positivity)
    (by linarith only [h']))), hx.2.trans_le (by linarith only [h'])⟩

private theorem events_inter : IsPiSystem events := by
  rintro _ ⟨m, A, B, hA, hB, rfl⟩ _ ⟨n, C, D, hC, hD, rfl⟩ _
  refine ⟨max m n, A ∩ C, B ∩ D, ?_, ?_, Set.inter_inter_inter_comm _ _ _ _⟩
  · exact MeasurableSet.inter (info_mono (upper_mono (le_max_left m n)) _ hA)
      (info_mono (upper_mono (le_max_right m n)) _ hC)
  · exact MeasurableSet.inter (info_mono (lower_mono (le_max_left m n)) _ hB)
      (info_mono (lower_mono (le_max_right m n)) _ hD)

private theorem generated :
    info (side 1) ⊔ info (closure (side 1))ᶜ ≤ MeasurableSpace.generateFrom events := by
  have hu (n : ℕ) : info (upper n) ≤ MeasurableSpace.generateFrom events := fun A hA =>
    MeasurableSpace.measurableSet_generateFrom
      ⟨n, A, Set.univ, hA, MeasurableSet.univ, (Set.inter_univ A).symm⟩
  have hl (n : ℕ) : info (lower n) ≤ MeasurableSpace.generateFrom events := fun B hB =>
    MeasurableSpace.measurableSet_generateFrom
      ⟨n, Set.univ, B, MeasurableSet.univ, hB, (Set.univ_inter B).symm⟩
  let _ : MeasurableSpace (Field 2) := MeasurableSpace.generateFrom events
  refine sup_le (Measurable.comap_le (Measurable.of_eval fun f => ?_))
    (Measurable.comap_le (Measurable.of_eval fun f => ?_))
  · obtain ⟨n, hn⟩ := exhaust f.property.1 (continuous_apply (1 : Fin 3))
      fun x hx => f.property.2 hx
    exact (evaluate f.property.1 fun x hx => hn n le_rfl x hx).mono (hu n) le_rfl
  · obtain ⟨n, hn⟩ := exhaust f.property.1 (continuous_apply (1 : Fin 3)).neg
      fun x hx => below (f.property.2 hx)
    exact (evaluate (U := lower n) f.property.1 fun x hx =>
      ⟨lt_neg_of_lt_neg (hn n le_rfl x hx).1, (hn n le_rfl x hx).2⟩).mono (hl n) le_rfl

private theorem event_zero (hs : Setting μ M W) (hZ : Thin μ R Z) {s : Set (Field 2)}
    (h : s ∈ events) : ∫ ω in s, Z ω ∂μ.toMeasure = 0 := by
  obtain ⟨n, A, B, hA, hB, rfl⟩ := h
  have hb (C : Set (Field 2)) (ω : Field 2) : |C.indicator (1 : Field 2 → ℝ) ω| ≤ 1 := by
    by_cases h : ω ∈ C <;> simp [h]
  have hi {U : Set (Point 2)} {C : Set (Field 2)} (hC : MeasurableSet[info U] C) :
      Measurable[info U] (C.indicator (1 : Field 2 → ℝ)) := by
    let _ : MeasurableSpace (Field 2) := info U
    exact measurable_one.indicator hC
  have h := hs.thin_split (d := 1 / (n + 1 : ℝ)) (L := n + 1) hZ (by positivity)
    (A := A.indicator 1) (B := B.indicator 1) (hi hA) (hb A) (hi hB) (hb B)
  rw [← integral_indicator ((info_le _ _ hA).inter (info_le _ _ hB))]
  refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) h
  by_cases h₁ : ω ∈ A <;> by_cases h₂ : ω ∈ B <;> simp [h₁, h₂]

theorem Setting.side_zero (hs : Setting μ M W) (hZ : Thin μ R Z) {s : Set (Field 2)}
    (h : MeasurableSet[info (side 1) ⊔ info (closure (side 1))ᶜ] s) :
    ∫ ω in s, Z ω ∂μ.toMeasure = 0 := by
  have hm : info (side 1) ⊔ info (closure (side 1))ᶜ ≤ borel (Field 2) :=
    sup_le (info_le _) (info_le _)
  have he : info (side 1) ⊔ info (closure (side 1))ᶜ = MeasurableSpace.generateFrom events := by
    refine le_antisymm generated (MeasurableSpace.generateFrom_le ?_)
    rintro _ ⟨n, A, B, hA, hB, rfl⟩
    have hp : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hu : upper n ⊆ side 1 := fun x hx => hp.trans hx.1
    have hl : lower n ⊆ (closure (side 1))ᶜ := fun x hx hc => by
      have hs' : side 1 ⊆ {x : Point 2 | 0 ≤ x 1} := fun y hy => le_of_lt (show 0 < y 1 from hy)
      have hx₁ : (0 : ℝ) ≤ x 1 :=
        closure_minimal hs' (isClosed_le continuous_const (continuous_apply _)) hc
      linarith only [hx.1, hx₁, hp]
    exact MeasurableSet.inter
      ((info_mono hu).trans (le_sup_left (a := info (side 1)) (b := info (closure (side 1))ᶜ)) A hA)
      ((info_mono hl).trans (le_sup_right (a := info (side 1)) (b := info (closure (side 1))ᶜ)) B hB)
  have hi : Integrable Z μ.toMeasure :=
    Integrable.of_bound hZ.measurable.aestronglyMeasurable 1 (.of_forall hZ.bound)
  induction s, h using MeasurableSpace.induction_on_inter he events_inter with
  | empty => simp
  | basic s hs' => exact event_zero hs hZ hs'
  | compl s hs' ih =>
    have h := integral_add_compl (hm s hs') hi
    rwa [ih, zero_add, hZ.mean] at h
  | iUnion f hd hf ih =>
    rw [integral_iUnion (fun n => hm _ (hf n)) hd hi.integrableOn]
    simp [ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
