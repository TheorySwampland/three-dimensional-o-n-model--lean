module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Stationary
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

/-! The angular potential and the axis window give two successive
equality criteria. The probability is taken on the cluster set itself,
so the action outside that set need not be measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Filter MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] {K : Set X} {S : ℝ → X → X}
  {m δ D : X → ℝ} {r : ℝ}

/-- Real-time dilations on the cluster set and the angular increment
identity. For each time we need continuity only on the cluster set. -/
structure Evolution (K : Set X) (S : ℝ → X → X) (m δ : X → ℝ) : Prop
    extends Increment K S m δ where
  zero : ∀ P ∈ K, S 0 P = P
  add : ∀ P ∈ K, ∀ s t, S (s + t) P = S s (S t P)
  continuous : ∀ t, ContinuousOn (S t) K
  upper : UpperSemicontinuousOn m K

/-- The axis comparison is required at only one positive time, and
only on orbits with identically zero angular deficit. -/
structure Axis (K : Set X) (S : ℝ → X → X) (δ D : X → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  continuous : ContinuousOn D K
  mono : ∀ P ∈ equality K S δ, D P ≤ D (S r P)
  rigid : ∀ P ∈ equality K S δ, D (S r P) = D P → ∀ t, S t P = P

theorem Axis.fixed_iff (a : Axis K S δ D r) (h : Increment K S m δ) {P : X} :
    P ∈ fixed K S ↔ P ∈ equality K S δ ∧ D (S r P) = D P :=
  ⟨fun hP => ⟨h.fixed_subset_equality hP, congrArg D (hP.2 r)⟩,
    fun hP => ⟨hP.1.1, a.rigid P hP.1 hP.2⟩⟩

namespace Evolution

def restrict (h : Evolution K S m δ) (t : ℝ) : K → K :=
  MapsTo.restrict (S t) K K fun _ hP => h.invariant _ hP t

theorem continuous_restrict (h : Evolution K S m δ) (t : ℝ) :
    Continuous (h.restrict t) :=
  (h.continuous t).mapsToRestrict _

theorem fixed_closed [T2Space X] (hs : ∀ t, ContinuousOn (S t) K) (hc : IsClosed K) :
    IsClosed (fixed K S) := by
  have he : fixed K S = ⋂ t, {P | P ∈ K ∧ S t P = P} := by
    ext P
    simp only [fixed, mem_ofPred_eq, mem_iInter, forall_and, forall_const]
  rw [he]
  exact isClosed_iInter fun t => hc.isClosed_eq (hs t) continuousOn_id

theorem fixed_compact [T2Space X] (h : Evolution K S m δ) (hc : IsCompact K) :
    IsCompact (fixed K S) :=
  hc.of_isClosed_subset (fixed_closed h.continuous hc.isClosed) fun _ hP => hP.1

section Measure

variable [MeasurableSpace ↥K] [BorelSpace ↥K] {ρ : Measure K} [IsFiniteMeasure ρ]

/-- Stationarity at the sampled time forces vanishing of the angular
deficit at every real time, on the same conull set. -/
theorem ae_equality (h : Evolution K S m δ) (hr : 0 < r)
    (hρ : MeasurePreserving (h.restrict r) ρ ρ) :
    ∀ᵐ P ∂ρ, P.val ∈ equality K S δ := by
  have hm : Measurable (K.domRestrict m) :=
    (upperSemicontinuousOn_iff_restrict.mpr h.upper).measurable
  have he := ae_constant (m := K.domRestrict m) hr hρ
    (fun P => Subtype.ext (h.zero _ P.property))
    (fun P s t => Subtype.ext (h.add _ P.property s t))
    (fun s => hm.comp (h.continuous_restrict s).measurable)
    (fun P => h.monotone P.property)
  filter_upwards [he] with P hP
  exact h.equality_of_constant P.property (q := m P.val) hP

/-- The second monotonicity is used after restricting to equality
orbits. No hypothesis on the axis window outside those orbits is needed. -/
theorem ae_fixed (h : Evolution K S m δ) (a : Axis K S δ D r)
    (hρ : MeasurePreserving (h.restrict r) ρ ρ) :
    ∀ᵐ P ∂ρ, P.val ∈ fixed K S := by
  have he := h.ae_equality a.pos hρ
  have hd : Measurable (K.domRestrict D) :=
    (continuousOn_iff_continuous_domRestrict.mp a.continuous).measurable
  have hs := ae_step hρ hd (he.mono fun P hP => a.mono P.val hP)
  filter_upwards [he, hs] with P hP hp
  exact (a.fixed_iff h.toIncrement).mpr ⟨hP, hp⟩

theorem support_subset [T2Space X] (h : Evolution K S m δ) (hc : IsCompact K)
    (a : Axis K S δ D r) (hρ : MeasurePreserving (h.restrict r) ρ ρ) :
    ρ.support ⊆ Subtype.val ⁻¹' fixed K S :=
  Measure.support_subset_of_isClosed
    ((fixed_closed h.continuous hc.isClosed).preimage continuous_subtypeVal) (h.ae_fixed a hρ)

end Measure

/-- Krylov–Bogolyubov for one sampling time supplies a stationary
probability. Both equalities then hold at a common point of its support. -/
theorem fixed_nonempty [T2Space X] (h : Evolution K S m δ)
    (hc : IsCompact K) (hn : K.Nonempty) (a : Axis K S δ D r) :
    (fixed K S).Nonempty := by
  let : MeasurableSpace ↥K := borel ↥K
  let : BorelSpace ↥K := ⟨rfl⟩
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hc
  have : Nonempty ↥K := hn.to_subtype
  obtain ⟨ρ, hρ, hreg, hprob⟩ := exists_measurePreserving_probabilityMeasure
    (h.continuous_restrict r)
  obtain ⟨P, hP⟩ := (show ∀ᵐ P ∂ρ, P ∈ ρ.support from Measure.support_mem_ae_of_regular).exists
  exact ⟨P.val, h.support_subset hc a hρ hP⟩

end Evolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
end
