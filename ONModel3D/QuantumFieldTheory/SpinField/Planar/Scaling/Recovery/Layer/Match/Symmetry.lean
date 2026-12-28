module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Rotate
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Monomial
import Mathlib.Tactic.Linarith

/-! Signed permutations of the two colors suffice to make the first
response matrix scalar. The letter rule need only intertwine these
specific isometries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics PhaseDiagram
open FixedCenter.Large.Charge (Pairing)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {μ : ProbabilityMeasure Ω} {A D : Finset Site} {F : Ω → ℝ}

theorem first_rotate (β : ℝ) (D : Finset Site) (hf : Continuous F)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (i : Fin 2) :
    first β D F i = 2 * ∫ u : Spin 2, (U u.val) i *
      (∫ σ, F (rotateConfig U σ) ∂(updateLaw β D (fun _ => u)).toMeasure) ∂sphereLaw 2 := by
  have hr (u : Spin 2) : wall β D F (fun _ => rotateSpin U u) =
      ∫ σ, F (rotateConfig U σ) ∂(updateLaw β D (fun _ => u)).toMeasure := by
    change (∫ σ, F σ ∂(updateLaw β D (rotateConfig U (fun _ => u))).toMeasure) = _
    rw [← rotate_updateLaw,rotateLaw,ProbabilityMeasure.toMeasure_map,
      integral_map (rotateConfig U).measurable.aemeasurable hf.aestronglyMeasurable]
  rw [first,← (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding]
  simp only [hr]
  rfl

theorem odd_mean (hμ : ResamplesWindow β A μ) (hi : Angle.Invariant β μ A)
    (hf : Continuous F) (hs : DependsOn F (A : Set Site))
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (h : ∀ σ, F (rotateConfig U σ) = -F σ) :
    (∫ σ, F σ ∂μ.toMeasure) = 0 := by
  let f : C(Pattern 2 A,ℝ) := ⟨inside A F,continuous_inside A hf⟩
  have hr (y : Pattern 2 A) : f (rotatePattern U A y) = -f y := by
    refine Eq.trans (hs ?_) (h (fillRegion A XY.aligned y))
    intro i hik
    change i ∈ A at hik
    rw [← rotate_fill]
    simp [fillRegion,hik]
  have he := (rotatePattern_measurePreserving U A).integral_comp
    (rotatePattern U A).measurableEmbedding (fun y => f y * windowDensity 2 A (β,μ) y)
  simp only [hi U,hr,neg_mul,integral_neg] at he
  have he' (σ : Ω) : observe f σ = F σ := inside_read hs σ
  simp_rw [← he']
  rw [integral_windowDensity hμ]
  linarith

def exchange (i j : Fin 2) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

theorem exchange_apply (i j : Fin 2) (x : SpinSpace 2) : exchange i j x i = x j := by
  change x (Equiv.swap i j i) = x j
  rw [Equiv.swap_apply_left]

def toggle (i : Fin 2) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := Pairing.flip (N := 2) i

theorem toggle_apply (i j : Fin 2) (x : SpinSpace 2) :
    toggle i x j = if i = j then -x j else x j := by
  simpa only [toggle,eq_comm (a := i) (b := j)] using! Pairing.flip_apply (N := 2) i j x


structure Colors (G : Fin 2 → Ω → ℝ) : Prop where
  flip : ∀ (i j : Fin 2) σ, G j (rotateConfig (toggle i) σ) =
    if i = j then -G j σ else G j σ
  swap : ∀ i j σ, G i (rotateConfig (exchange i j) σ) = G j σ

variable {G : Fin 2 → Ω → ℝ}

theorem Colors.of_covariant {V : Ω → SpinSpace 2} (h : Covariant V) :
    Colors (fun i σ => V σ i) where
  flip i j σ := by rw [h,toggle_apply]
  swap i j σ := by rw [h,exchange_apply]

theorem Colors.centered (h : Colors G) (hμ : ResamplesWindow β A μ)
    (hi : Angle.Invariant β μ A) (i : Fin 2)
    (hf : Continuous (G i)) (hs : DependsOn (G i) (A : Set Site)) :
    (∫ σ, G i σ ∂μ.toMeasure) = 0 :=
  odd_mean hμ hi hf hs (toggle i) fun σ => by rw [h.flip,ite_eq_left rfl]

theorem Colors.matrix (h : Colors G) (β : ℝ) (D : Finset Site)
    (hf : ∀ i, Continuous (G i)) (i j : Fin 2) :
    first β D (G j) i = if i = j then first β D (G 0) 0 else 0 := by
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl,first_rotate β D (hf 0) (exchange 0 j)]
    simp only [exchange_apply,h.swap,first,wall]
  · rw [ite_eq_right hij]
    have he := first_rotate β D (hf j) (toggle i) i
    have hw (x : SpinSpace 2) : toggle i x i = -x i :=
      (Pairing.flip_apply (N := 2) i i x).trans (ite_eq_left rfl)
    simp only [hw,h.flip,ite_eq_right hij,neg_mul,integral_neg] at he
    unfold first wall at he ⊢
    linarith

theorem Colors.linear (h : Colors G) (hμ : ResamplesWindow β A μ)
    (hi : Angle.Invariant β μ A) (D : Finset Site)
    (hf : ∀ i, Continuous (G i)) (hs : ∀ i, DependsOn (G i) (A : Set Site))
    (j : Fin 2) (v : Fin 2 → ℝ) :
    linear β μ D (G j) v = first β D (G 0) 0 * v j := by
  rw [Match.linear,h.centered hμ hi j (hf j) (hs j),zero_add,Finset.sum_eq_single j]
  · rw [h.matrix β D hf j j,ite_eq_left rfl]
  · intro i _ hij
    rw [h.matrix β D hf i j,ite_eq_right hij,zero_mul]
  · exact fun hj => False.elim (hj (Finset.mem_univ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
