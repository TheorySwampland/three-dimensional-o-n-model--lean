module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Definition.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
import NonzeroQFT.AngularVolume

/-! The current inherits the magnetic majorant from any splitting with fixed
separated spectators. Its local norm is uniform in its position, also when the
position lies inside a magnetic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Stress.Geometry Stress.Insertion
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open Filter MeasureTheory
open scoped Topology ENNReal ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B q : ℝ} {G : Mixed}
  {v : Point 2} {n : ℕ}

/-- The current polarized along v at p, followed by real spin components. -/
def flow (G : Mixed) (v : Point 2) (l : Fin n → Fin 2) (p : Point 2) (y : Config 2 n) : ℝ :=
  G (n + 1) (Fin.cons (.inr ((), v)) (Current.spin ∘ l)) (Fin.cons p y)

/-- Splitting at each fixed separated configuration. No rate and no bound near
coincidences are part of this condition. -/
def HasPairLimit (K : Kernel 2) (G : Mixed) (Δ B : ℝ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 2) (v p : Point 2) (y : Config 2 n), radius v = 1 →
    Function.Injective (Fin.cons p y : Config 2 (n + 1)) →
      Tendsto (fun h => pair K Δ B h v p l y) (𝓝[>] 0) (𝓝 (flow G v l p y))

theorem profile_limit (hs : HasPairLimit K G Δ B) (hv : radius v = 1) :
    ∃ c : ℝ, Tendsto (profile K Δ B v) (𝓝[>] 0) (𝓝 c) := by
  have h₀ := axis_ne hv
  refine ⟨_, tendsto_finsetSum _ fun s _ => (hs 2 (colors s) v 0 ![-v, v] hv ?_).const_mul _⟩
  exact injective_three (neg_ne_zero.mpr h₀).symm h₀.symm fun he => h₀ (neg_eq_self.mp he)

theorem flow_ordered (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hv : radius v = 1) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      ∀ (p : Point 2) (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
        (∀ i, 2 ≤ r * radius (y i - p)) →
        |flow G v l p y| ≤ C * r ^ 2 * orderedWeight Δ p y := by
  obtain ⟨C, hC, δ, hδ, hu⟩ := pair_ordered hν hS h hv n (profile_limit hs hv)
  refine ⟨C, hC, fun r hr p l y hy hd => ?_⟩
  have hi : Function.Injective (Fin.cons p y : Config 2 (n + 1)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, hy⟩
    rintro ⟨i, rfl⟩
    have hi := hd i
    norm_num [radius] at hi
  refine le_of_tendsto (hs n l v p y hv hi).abs ?_
  filter_upwards [self_mem_nhdsWithin, ((Radial.tendsto_width hr).mono_right
    nhdsWithin_le_nhds).eventually_lt_const hδ] with ε hε he
  exact hu r hr ε hε he p l y hy hd

/-- Turn a bound at every admissible scale into the marked majorant. -/
theorem enorm_envelope (hq : 0 ≤ q) {C r a : ℝ} (hC : 0 ≤ C) {p : Point 2} {y : Config 2 n}
    (hy : ∀ i, y i ≠ p) (hr : r = 1 ∨ ∃ i, r = 2 / radius (y i - p))
    (ha : |a| ≤ C * r ^ 2 * orderedWeight Δ p y) :
    ‖a‖ₑ ^ q ≤ ENNReal.ofReal C ^ q * 4 ^ q * envelope Δ q p y := by
  have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ha) hq
  rw [← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (mul_nonneg hC (sq_nonneg r)),
    ENNReal.ofReal_mul hC, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ENNReal.mul_rpow_of_nonneg _ _ hq] at h
  refine h.trans ?_
  rw [envelope, mul_assoc, mul_assoc, ← mul_assoc (4 ^ q)]
  exact mul_le_mul_right (mul_le_mul_left (scale_marks hq p y hy hr) _) _

theorem flow_envelope (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hv : radius v = 1) (hq : 0 ≤ q) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (p : Point 2) (l : Fin n → Fin 2) (y : Config 2 n),
      Function.Injective (Fin.cons p y : Config 2 (n + 1)) →
        ‖flow G v l p y‖ₑ ^ q ≤ C * envelope Δ q p y := by
  obtain ⟨C, hC, hu⟩ := flow_ordered hν hS h hs hv n
  refine ⟨ENNReal.ofReal C ^ q * 4 ^ q, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofNat_ne_top), fun p l y hi => ?_⟩
  obtain ⟨hp, hy⟩ := Fin.cons_injective_iff.mp hi
  have hy' (i : Fin n) : y i ≠ p := fun he => hp ⟨i, he⟩
  obtain ⟨r, hr, hd, he⟩ := nearest_scale p y hy'
  exact enorm_envelope hq hC.le hy' he (hu r hr p l y hy hd)

/-- Almost every magnetic configuration avoids a prescribed center. -/
theorem ae_injective_center (p : Point 2) (n : ℕ) :
    ∀ᵐ y : Config 2 n, Function.Injective (Fin.cons p y : Config 2 (n + 1)) := by
  have hp (i : Fin n) : ∀ᵐ y : Config 2 n, y i ≠ p :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure (Point 2))) i).ae
      (Measure.ae_ne volume p)
  filter_upwards [ae_injective_config n, ae_all_iff.mpr hp] with y hy hn
  exact Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => hn i hi, hy⟩

private theorem measurable_of_open {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {ρ : Measure X} {f : X → ℝ}
    {U : Set X} (hU : IsOpen U) (hf : ContinuousOn f U) (hm : ∀ᵐ x ∂ρ, x ∈ U) :
    AEStronglyMeasurable f ρ := by
  have h := hf.aestronglyMeasurable (μ := ρ) hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hm] at h

theorem flow_continuousOn
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}) (v : Point 2)
    (l : Fin n → Fin 2) : ContinuousOn (fun w : Point 2 × Config 2 n => flow G v l w.1 w.2)
      {w | Function.Injective (Fin.cons w.1 w.2 : Config 2 (n + 1))} := by
  have hc : Continuous fun w : Point 2 × Config 2 n => (Fin.cons w.1 w.2 : Config 2 (n + 1)) :=
    continuous_fst.finCons (A := fun _ : Fin (n + 1) => Point 2) continuous_snd
  exact (hg _ _).continuousOn.comp hc.continuousOn fun _ hw => hw

theorem flow_measurable
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}) (v : Point 2)
    (l : Fin n → Fin 2) :
    AEStronglyMeasurable fun w : Point 2 × Config 2 n => flow G v l w.1 w.2 := by
  have hc : Continuous fun w : Point 2 × Config 2 n => (Fin.cons w.1 w.2 : Config 2 (n + 1)) :=
    continuous_fst.finCons (A := fun _ : Fin (n + 1) => Point 2) continuous_snd
  exact measurable_of_open ((Stress.Fixed.Construction.isOpen_injective_config (n + 1)).preimage hc)
    (flow_continuousOn hg v l) (ae_injective_cons n)

theorem flow_slice_measurable
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}) (v : Point 2)
    (l : Fin n → Fin 2) (p : Point 2) : AEStronglyMeasurable (flow G v l p) := by
  have hc : Continuous fun y : Config 2 n => (Fin.cons p y : Config 2 (n + 1)) :=
    continuous_const.finCons (A := fun _ : Fin (n + 1) => Point 2) continuous_id
  exact measurable_of_open ((Stress.Fixed.Construction.isOpen_injective_config (n + 1)).preimage hc)
    ((flow_continuousOn hg v l).comp (g := fun w : Point 2 × Config 2 n => flow G v l w.1 w.2)
      (f := fun y => (p, y)) (continuous_const.prodMk continuous_id).continuousOn
      fun _ hy => hy) (ae_injective_center p n)

/-- The norm on every finite magnetic box is bounded uniformly in the center. -/
theorem flow_norm (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hv : radius v = 1) (hq : 1 ≤ q) (hq' : q * (2 + Δ) < 3) {L : Set (Point 2)}
    (hL : volume L ≠ ⊤) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (p : Point 2) (l : Fin n → Fin 2),
      ∫⁻ y in Set.univ.pi (fun _ : Fin n => L), ‖flow G v l p y‖ₑ ^ q ≤ C := by
  obtain ⟨C, hC, hc⟩ := flow_envelope hν hS h hs hv (zero_le_one.trans hq) n
  obtain ⟨D, hD, hd⟩ := envelope_integral (one_half_pos.trans h.lower) hq hq' hL n
  refine ⟨C * D, ENNReal.mul_ne_top hC hD, fun p l => ?_⟩
  calc
    _ ≤ ∫⁻ y in Set.univ.pi (fun _ : Fin n => L), C * envelope Δ q p y :=
      lintegral_mono_ae (ae_restrict_of_ae ((ae_injective_center p n).mono (hc p l)))
    _ = C * ∫⁻ y in Set.univ.pi (fun _ : Fin n => L), envelope Δ q p y :=
      lintegral_const_mul _ (measurable_envelope Δ q p)
    _ ≤ _ := mul_le_mul_right (hd p) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
