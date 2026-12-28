module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Smear

/-!
# The pointwise charge identity on magnetic words

Take an angle that is constant near every spin. The smeared Ward
identity on tests supported near the spins then holds at each separated
configuration, for one current component contracted with the gradient.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Scaling NonGaussian Filter MeasureTheory
open Current.Insertion (flow slope slope_continuous slope_compact turn exchange tests
  variation_flip moment_tests)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {G : Mixed} {L : Insertion}
  {n : ℕ} {l : Fin n → Fin 2} {y : Config 2 n} {ξ : RealTest}

/-- The current contracted with the gradient of the angle. -/
def gradientFlow (G : Mixed) (ξ : RealTest) (l : Fin n → Fin 2) (x : Config 2 n) : ℝ :=
  ∑ i : Fin 3, ∫ p, slope ξ i p * flow G (axis i) l p x

/-- Rotation of each spin by the angle at its position. -/
def rotated (K : Kernel 2) (ξ : RealTest) (l : Fin n → Fin 2) (x : Config 2 n) : ℝ :=
  ∑ k, turn (l k) * K n (exchange k l) x * ξ (x k)

/-- Spins at distinct positions outside the support of the gradient. -/
def Clear (ξ : RealTest) (x : Config 2 n) : Prop :=
  Function.Injective x ∧ ∀ i k, x k ∉ tsupport (slope ξ i)

theorem clear_open (ξ : RealTest) : IsOpen {x : Config 2 n | Clear ξ x} := by
  have he : {x : Config 2 n | Clear ξ x} = {x | Function.Injective x} ∩
      ⋂ i, ⋂ k, {x | x k ∉ tsupport (slope ξ i)} := by
    ext x
    simp [Clear]
  rw [he]
  refine (Stress.Fixed.Construction.isOpen_injective_config n).inter ?_
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
    (isClosed_tsupport _).isOpen_compl.preimage (continuous_apply k)

theorem flow_continuousAt
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}) (i : Fin 3)
    {x : Config 2 n} {p : Point 2} (hx : Clear ξ x) (hp : p ∈ tsupport (slope ξ i)) :
    ContinuousAt (fun q : Config 2 n × Point 2 => flow G (axis i) l q.2 q.1) (x, p) := by
  have hi : Function.Injective (Fin.cons p x : Config 2 (n + 1)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => hx.2 i k (hk ▸ hp), hx.1⟩
  have hc : Continuous fun q : Config 2 n × Point 2 => (Fin.cons q.2 q.1 : Config 2 (n + 1)) :=
    continuous_snd.finCons (A := fun _ : Fin (n + 1) => Point 2) continuous_fst
  exact ((hg _ _).continuousOn.continuousAt
    ((Stress.Fixed.Construction.isOpen_injective_config (n + 1)).mem_nhds hi)).comp
      (f := fun q : Config 2 n × Point 2 => (Fin.cons q.2 q.1 : Config 2 (n + 1)))
      hc.continuousAt

theorem integrand_continuousAt
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}) (i : Fin 3)
    {x : Config 2 n} (hx : Clear ξ x) (p : Point 2) :
    ContinuousAt (fun q : Config 2 n × Point 2 => slope ξ i q.2 * flow G (axis i) l q.2 q.1)
      (x, p) := by
  by_cases hp : p ∈ tsupport (slope ξ i)
  · exact ((slope_continuous (ξ.smooth 1) i).comp continuous_snd).continuousAt.mul
      (flow_continuousAt hg i hx hp)
  · have he : (fun q : Config 2 n × Point 2 => slope ξ i q.2 * flow G (axis i) l q.2 q.1)
        =ᶠ[𝓝 (x, p)] fun _ => 0 := by
      filter_upwards [((isClosed_tsupport (slope ξ i)).isOpen_compl.preimage
        continuous_snd).mem_nhds (show (x, p) ∈ _ from hp)] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
    exact continuousAt_const.congr he.symm

theorem gradientFlow_continuousOn (hξ : HasCompactSupport ⇑ξ)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}) (l : Fin n → Fin 2) :
    ContinuousOn (gradientFlow G ξ l) {x | Clear ξ x} := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  refine continuousOn_integral_of_compact_support (μ := volume)
    (f := fun (x : Config 2 n) (p : Point 2) => slope ξ i p * flow G (axis i) l p x)
    (slope_compact hξ i) (fun q hq => ?_) fun x p _ hp => ?_
  · exact (integrand_continuousAt hg i hq.1 q.2).continuousWithinAt
  · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]

theorem rotated_continuousOn
    (hk : ∀ n l, ContinuousOn (K n l) {x : Config 2 n | Function.Injective x})
    (ξ : RealTest) (l : Fin n → Fin 2) :
    ContinuousOn (rotated K ξ l) {x | Clear ξ x} := by
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact (continuousOn_const.mul ((hk n _).mono (show {x : Config 2 n | Clear ξ x} ⊆
    {x | Function.Injective x} from fun x hx => hx.1))).mul
    (ξ.continuous.comp (continuous_apply k)).continuousOn

section Tests

variable (φ : Fin n → RealTest) (l : Fin n → Fin 2)

/-- One component test for each spin label. -/
def words : Fin n → SpinTest 2 := fun k => componentTest (l k) (φ k)

theorem words_apply (k : Fin n) (x : Point 2) (a : Fin 2) :
    words φ l k x a = if a = l k then φ k x else 0 :=
  Stress.Geometry.Probe.spin_component (l k) (φ k) x a

theorem words_compact (hφ : ∀ k, HasCompactSupport ⇑(φ k)) (k : Fin n) :
    HasCompactSupport ⇑(words φ l k) :=
  (hφ k).of_isClosed_subset (isClosed_tsupport _)
    (Stress.Geometry.Probe.component_support (l k) (φ k))

theorem words_product (l' : Fin n → Fin 2) (x : Config 2 n) :
    (∏ k, words φ l k (x k) (l' k)) = if l' = l then ∏ k, φ k (x k) else 0 := by
  split_ifs with h
  · subst h
    exact Finset.prod_congr rfl fun k _ => by rw [words_apply, ite_eq_left rfl]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [words_apply, ite_eq_right hk])

theorem tests_rotated (ξ : RealTest) (k : Fin n) (l' : Fin n → Fin 2)
    (x : Config 2 n) :
    tests (Function.update (words φ l) k (variation ξ (words φ l k))) l' x =
      if l' = exchange k l then turn (l k) * ξ (x k) * ∏ j, φ j (x j) else 0 := by
  unfold tests
  split_ifs with h
  · subst h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun j => φ j (x j)) (Finset.mem_univ k)]
    simp only [exchange, Function.update_self, variation_flip, words_apply, ite_true]
    rw [← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj), words_apply, ite_eq_left rfl]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hjk : j = k
    · subst hjk
      rw [exchange, Function.update_self] at hj
      have he : l' j = Current.Insertion.flip (Current.Insertion.flip (l j)) := by
        rw [Current.Insertion.flip_flip]
        revert hj
        generalize l' j = a
        generalize l j = b
        revert a b
        decide
      have hn : Current.Insertion.flip (l j) ≠ l j := by
        generalize l j = b
        revert b
        decide
      rw [Function.update_self, he, variation_flip, words_apply, ite_eq_right hn, mul_zero]
    · rw [exchange, Function.update_of_ne hjk] at hj
      rw [Function.update_of_ne hjk, words_apply, ite_eq_right hj]

end Tests

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
