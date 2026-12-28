module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Projection

/-! The four mass thresholds at one end of the band. Only the active
cluster count, a separating detector and the four one-colour comparisons
are needed under the original charge experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open MeasureTheory Colour

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The representatives and signs are identified before making any
lower bound on the mass of their clusters. -/
def representative (a : Local) (σ : SpinConfiguration 2) (k : Leg) (z : Site) : Prop :=
  z ∈ a.active k ∧ (∀ x ∈ a.active k, a.cluster k.1 x = a.cluster k.1 z) ∧
    (if k.2 then 0 < (σ z).val k.1 else (σ z).val k.1 < 0)

def four (spin : Ω → SpinConfiguration 2) (A : Ω → Local) : Set Ω :=
  {ω | ∀ k, ∃ z, representative (A ω) (spin ω) k z}

def endpoint (spin : Ω → SpinConfiguration 2) (A : Ω → Local) (t : ℝ) (n : ℕ) (b : ℝ) :
    Set Ω := {ω | (A ω).Good t n b (spin ω)}

namespace Detector

variable (D : Detector) (spin : Ω → SpinConfiguration 2) (A : Ω → Local) (t : ℝ) (n : ℕ)

def low : Set Ω := {ω | D.read t n (spin ω) < 2 / 3}

def high : Set (SpinConfiguration 2) := {σ | 1 / 3 < D.read t n σ}

/-- A false positive after setting the active signs of one colour equal. -/
def error (k : Leg) : Set Ω :=
  four spin A ∩ {ω | ∃ z, representative (A ω) (spin ω) k z ∧
    reset (A ω) k z (spin ω) ∈ D.high t n}

variable {spin A t n} {b : ℝ}

omit [MeasurableSpace Ω] in
theorem cover (ht : 0 < t) (hn : 0 < n) (hb : 6 * D.L * D.C * b ≤ 1) :
    (endpoint spin A t n b)ᶜ ⊆
      (four spin A)ᶜ ∪ (D.low spin t n ∪ ⋃ k, D.error spin A t n k) := by
  intro ω hω
  by_cases ha : ω ∈ four spin A
  · refine Or.inr ?_
    by_cases hs : D.read t n (spin ω) < 2 / 3
    · exact Or.inl hs
    refine Or.inr (Classical.byContradiction fun he => hω fun k => ?_)
    obtain ⟨z, hz, ho, hv⟩ := ha k
    refine ⟨z, hz, ho, hv, D.mass_lower ht hn hb k z (le_of_not_gt hs) ?_⟩
    exact le_of_not_gt fun h => he (Set.mem_iUnion.mpr ⟨k, ha, z, ⟨hz, ho, hv⟩, h⟩)
  · exact Or.inl ha

/-- A quantitative estimate at fixed lattice spacing. A different
comparison cost is allowed at each end. -/
theorem loss_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (ht : 0 < t) (hn : 0 < n) (hb : 6 * D.L * D.C * b ≤ 1) {r : ℝ}
    (he : ∀ k, μ.real (D.error spin A t n k) ≤ r) :
    μ.real (endpoint spin A t n b)ᶜ ≤
      μ.real (four spin A)ᶜ + (μ.real (D.low spin t n) + 4 * r) := by
  refine (measureReal_mono (D.cover ht hn hb)).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))))
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => he k)
  simpa only [Finset.sum_const, Finset.card_univ, Leg, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
    show (2 : ℝ) * 2 = 4 by norm_num] using h

end Detector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
