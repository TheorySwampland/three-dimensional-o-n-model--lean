module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Calculus
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Converge
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Laplace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Gap
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.ShiftDerivativeLimit

/-! A slot inserts a scalar test into a joint test by a local operation: it commutes
with translations and does not enlarge the open set on which the test vanishes. The
components and the curl of a component are slots. Products of slots give multilinear
forms in scalar tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

/-- A local translation-covariant insertion of a scalar test. -/
structure IsSlot (L : RealTest →ₗ[ℝ] Test) : Prop where
  shift : ∀ (x : Point 2) (f : RealTest), L (shiftProbe x f) = shift x (L f)
  local_zero : ∀ (U : Set (Point 2)), IsOpen U → ∀ f : RealTest, (∀ x ∈ U, f x = 0) →
    ∀ a, ∀ x ∈ U, L f a x = 0

namespace IsSlot

variable {L : RealTest →ₗ[ℝ] Test}

theorem tsupport_subset (h : IsSlot L) (f : RealTest) (a : Option (Fin 3)) :
    tsupport (⇑(L f a)) ⊆ tsupport (⇑f) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  by_contra hn
  exact hx (h.local_zero _ (isClosed_tsupport (⇑f)).isOpen_compl f
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) a x hn)

theorem compact (h : IsSlot L) {f : RealTest} (hf : HasCompactSupport (⇑f)) : Compact (L f) :=
  fun a => hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (h.tsupport_subset f a)

end IsSlot

theorem isSlot_single (a : Option (Fin 3)) :
    IsSlot (LinearMap.single ℝ (fun _ : Option (Fin 3) => RealTest) a) where
  shift x f := by
    funext b
    by_cases h : b = a
    · subst h
      simp [Joint.shift]
    · simp [Joint.shift, h, shiftProbe]
  local_zero U _ f hf b x hx := by
    by_cases h : b = a
    · subst h
      simpa using hf x hx
    · simp [h]

theorem axisDerivative_zero_on {U : Set (Point 2)} (hU : IsOpen U) {f : RealTest}
    (hf : ∀ x ∈ U, f x = 0) (i : Fin 3) : ∀ x ∈ U, axisDerivative i f x = 0 := by
  intro x hx
  have h : ⇑f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy using hf y hy
  change fderiv ℝ (⇑f) x (Pi.single i 1) = 0
  rw [h.fderiv_eq, fderiv_fun_const]
  rfl

theorem curlLinear_apply (h : Fin 3 → RealTest) : curlLinear h = curl h := rfl

/-- The current tested by the curl of one component. -/
def curlSlot (i : Fin 3) : RealTest →ₗ[ℝ] Test :=
  (cur ∘ₗ curlLinear) ∘ₗ LinearMap.single ℝ (fun _ : Fin 3 => RealTest) i

theorem curlSlot_apply (i : Fin 3) (f : RealTest) : curlSlot i f = cur (curl (Pi.single i f)) := rfl

theorem isSlot_curl (i : Fin 3) : IsSlot (curlSlot i) where
  shift x f := by
    have h (j : Fin 3) : (Pi.single i (shiftProbe x f) : Fin 3 → RealTest) j =
        shiftProbe x ((Pi.single i f : Fin 3 → RealTest) j) := by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj, shiftProbe]
    funext a
    cases a with
    | none => simp [curlSlot_apply, Joint.shift, shiftProbe]
    | some j =>
      simp only [curlSlot_apply, cur_some, Joint.shift, curl, h, axisDerivative_shiftProbe]
      simp only [shiftProbe, map_sub]
  local_zero U hU f hf a x hx := by
    have h (j : Fin 3) : ∀ y ∈ U, (Pi.single i f : Fin 3 → RealTest) j y = 0 := by
      intro y hy
      by_cases hj : j = i
      · subst hj
        simpa using hf y hy
      · simp [hj]
    cases a with
    | none => rfl
    | some j =>
      have h1 := axisDerivative_zero_on hU (h (j+2)) (j+1) x hx
      have h2 := axisDerivative_zero_on hU (h (j+1)) (j+2) x hx
      exact (congrArg₂ (· - ·) h1 h2).trans (sub_zero 0)

namespace System

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m) {n : ℕ}

/-- The moment of a product of slots as a multilinear form of the scalar tests. -/
def form (L : Fin n → RealTest →ₗ[ℝ] Test) : (Fin n → RealTest) →ₘₗ[ℝ] ℝ :=
  S.mean.compMultilinearMap ((MultilinearMap.mkPiAlgebra ℝ (Fin n) 𝒜).compLinearMap
    fun i => S.field ∘ₗ L i)

theorem form_apply (L : Fin n → RealTest →ₗ[ℝ] Test) (f : Fin n → RealTest) :
    S.form L f = S.mean (∏ i, S.field (L i (f i))) := rfl

variable {S} {ι : Type} {l : Filter ι}

/-- Convergence of tests in the Schwartz topology gives convergence in all moments. -/
theorem conv_field {v : ι → Test} {v₀ : Test} (h : ∀ a, Tendsto (fun i => v i a) l (𝓝 (v₀ a))) :
    Conv S l (fun i => S.field (v i)) (S.field v₀) := by
  have hs (w : Test) : S.field w = ∑ a, S.field (Pi.single a (w a)) := by
    rw [← map_sum, Finset.univ_sum_single]
  have h1 : (fun i => S.field (v i)) = fun i => ∑ a, S.field (Pi.single a (v i a)) :=
    funext fun i => hs (v i)
  rw [h1, hs v₀]
  refine Conv.sum _ fun a _ n hn => ?_
  obtain ⟨p, hp, hb⟩ := S.field_bound n a
  have hc : Tendsto (fun i => p (v i a - v₀ a) ^ (2*n)) l (𝓝 0) := by
    have h1 := ((hp.tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr (h a))).pow (2*n)
    rwa [map_zero, zero_pow (by omega)] at h1
  refine squeeze_zero (fun i => S.mean_even_nonneg _ _) (fun i => ?_) hc
  rw [← map_sub, ← Pi.single_sub]
  exact hb _

theorem tendsto_shift (v : Test) (x : Point 2) (a : Option (Fin 3)) :
    Tendsto (fun z => shift z v a) (𝓝 x) (𝓝 (shift x v a)) := by
  have h := ((continuous_real_shift (v a)).comp continuous_neg).tendsto x
  simp only [Function.comp_def, neg_neg] at h
  exact h

end System

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
