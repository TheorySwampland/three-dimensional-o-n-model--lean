module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Colour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Cut

/-! Both local cluster records are retained when the bond experiment is
completed over the doubly cut graph. Opposite signs of one colour cannot
merge. The local lower bound thus passes to four simultaneous pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Colour

open MeasureTheory

/-- The cluster labels in one end band and the sites on active crossings
of each colour and sign. -/
structure Local where
  cluster : Cluster
  active : Leg → Set Site

/-- Completing the surrounding graph can join local clusters. -/
def Local.Refines (a : Local) (c : Cluster) : Prop :=
  ∀ j x y, a.cluster j x = a.cluster j y → c j x = c j y

/-- The successful local event from `flux/mass.md`: one active cluster
of each sign, with a representative of that sign and enough magnetization. -/
def Local.Good (a : Local) (t : ℝ) (n : ℕ) (b : ℝ) (σ : SpinConfiguration 2) : Prop :=
  ∀ k, ∃ z ∈ a.active k,
    (∀ x ∈ a.active k, a.cluster k.1 x = a.cluster k.1 z) ∧
    (if k.2 then 0 < (σ z).val k.1 else (σ z).val k.1 < 0) ∧
    b ≤ mass a.cluster (fun _ => a.cluster k.1 z) t n σ k

/-- The full crossing visits the two active local clusters. -/
def Through (a a' : Local) (c : Cluster) (k : Leg) : Prop :=
  ∃ x ∈ a.active k, ∃ y ∈ a'.active k, c k.1 x = c k.1 y

/-- A completed cluster cannot contain two opposite spins of its colour. -/
def Compatible (c : Cluster) (σ : SpinConfiguration 2) : Prop :=
  ∀ j x y, c j x = c j y → 0 ≤ (σ x).val j * (σ y).val j

variable {c : Cluster} {σ : SpinConfiguration 2} {t b : ℝ} {n : ℕ}
  {a a' : Local}

private theorem mass_mono (h : a.Refines c) (ht : 0 < t) (hn : 0 < n)
    {k : Leg} {z : Site} {L : Leg → Site} (hz : c k.1 z = L k) :
    mass a.cluster (fun _ => a.cluster k.1 z) t n σ k ≤ mass c L t n σ k := by
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : a.cluster k.1 x = a.cluster k.1 z
  · rw [ite_eq_left hx, ite_eq_left ((h _ _ _ hx).trans hz)]
  · rw [ite_eq_right hx]
    exact ite_nonneg (div_nonneg (abs_nonneg _) (unit_pos ht hn).le) le_rfl

/-- Use the same four labels for the inner and outer readings. The
non-merger argument needs the actual signs only at the inner end. -/
theorem carries_of_through (ht : 0 < t) (hn : 0 < n) (hs : Compatible c σ)
    (hi : a.Refines c) (ho : a'.Refines c) (h : a.Good t n b σ) (h' : a'.Good 1 n b σ)
    (hx : ∀ k, Through a a' c k) : Carries c t n b σ := by
  choose z hz using h
  choose z' hz' using h'
  let L : Leg → Site := fun k => c k.1 (z k)
  refine ⟨L, ?_, fun k => (hz k).2.2.2.trans (mass_mono hi ht hn rfl), ?_⟩
  · intro j he
    have hneg : (σ (z (j, false))).val j < 0 := (hz (j, false)).2.2.1
    have hpos : 0 < (σ (z (j, true))).val j := (hz (j, true)).2.2.1
    exact (mul_neg_of_neg_of_pos hneg hpos).not_ge (hs _ _ _ he)
  · intro k
    obtain ⟨x, hxi, y, hyo, hxy⟩ := hx k
    have hnear := hi _ _ _ ((hz k).2.1 x hxi)
    have hfar := ho _ _ _ ((hz' k).2.1 y hyo)
    have he : c k.1 (z' k) = L k := hfar.symm.trans (hxy.symm.trans hnear)
    exact (hz' k).2.2.2.trans (mass_mono ho zero_lt_one hn he)

variable {Ω : Type*} [MeasurableSpace Ω] {spin : Ω → SpinConfiguration 2}
  {P : ProbabilityMeasure Ω} {C : Ω → Cluster}

/-- Sufficient local inputs for the `colour` line of `Exclusion.Cut`.
The full cluster map is for the two-cut graph. Each local record has
the same endpoint and missing-sign tests as in the deletion comparison. -/
theorem Bound.local_event (h : Bound spin P C t n) (hs : Measurable spin)
    (ht : 0 < t) (hn : 0 < n) (hb : 0 ≤ b) (r : Trial Ω) (hr : MeasurableSet r.success)
    (hlocal : ∀ᵐ ω ∂P.toMeasure, Compatible (C ω) (spin ω) ∧
      ∃ u v : Local, u.Refines (C ω) ∧ v.Refines (C ω) ∧
        (ω ∈ r.endpoint false → u.Good t n b (spin ω)) ∧
        (ω ∈ r.endpoint true → v.Good 1 n b (spin ω)) ∧
        (∀ k : Leg, ω ∉ r.miss (finTwoEquiv k.1, k.2) → Through u v (C ω) k)) :
    b ^ 8 * P.toMeasure.real r.success ≤ pairing spin P t n / 16 := by
  refine h.event hs ht hn hb hr ?_
  filter_upwards [hlocal] with ω hω hgood
  obtain ⟨hc, u, v, hu, hv, hi, ho, hx⟩ := hω
  exact carries_of_through ht hn hc hu hv (hi hgood.1.1) (ho hgood.1.2)
    (fun k => hx k fun hk => hgood.2 (Set.mem_iUnion.mpr ⟨_, hk⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Colour
