module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Gibbs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Outer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Substitute
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reflected square of a local observable times a word of distant spins.
Each distant spin and its mirror image cost one magnetic leg, and the local
observable enters through its conditional second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open LayerBridge.Exterior
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Contact (project project_continuous project_depends)
open Plate.Lattice (square)
open Gaussian.Read (outer_bound word_continuous)

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

private theorem mirror_zero (x : Site) : θ x 0 = -x 0 := by simp [axisReflection]

private theorem mirror_twice (x : Site) : θ (θ x) = x := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [axisReflection]
  · simp [axisReflection,h]

private theorem mirror_ball (c x : Site) (d : ℕ) :
    x ∈ move (θ c) (box d) ↔ θ x ∈ move c (box d) := by
  rw [StatisticalMechanics.Stiffness.Geometry.mem_move_box,
    StatisticalMechanics.Stiffness.Geometry.mem_move_box]
  refine forall_congr' fun i => ?_
  by_cases h : i = 0
  · subst i
    rw [mirror_zero,mirror_zero,show x 0 - -c 0 = -(-x 0 - c 0) by ring,abs_neg]
  · simp [axisReflection,h]

variable {n : ℕ} {T : Finset Site} {W : Ω → ℝ} {w : Fin n → Site} {d : ℕ}

private theorem update_word (b : Length.Band) (hW : Continuous W) (l : Fin n → Fin 2)
    (hT : ∀ x ∈ neighborhood T, x 0 < 0) (hw : ∀ i, w i 0 < 0) (hwT : ∀ i, w i ∉ T)
    {G : Ω → ℝ} (hG : Continuous G) (hGs : DependsOn G (neighborhood T : Set Site)) :
    (∫ σ, W σ * ((∏ i, (σ (w i)).val (l i)) * (G (σ ∘ θ) * ∏ i, (σ (θ (w i))).val (l i)))
      ∂(XY.freeState b).toMeasure) =
    ∫ σ, project b T W σ * ((∏ i, (σ (w i)).val (l i)) *
      (G (σ ∘ θ) * ∏ i, (σ (θ (w i))).val (l i))) ∂(XY.freeState b).toMeasure := by
  have hr : Continuous fun σ : Ω => σ ∘ θ := continuous_pi fun x => continuous_apply _
  refine Contact.integral_update_mul (XY.freeState_gibbs b) T hW
    ((word_continuous l w).mul ((hG.comp hr).mul (word_continuous l fun i => θ (w i)))) ?_
  intro σ η
  have hneg {x : Site} (hx : x 0 < 0) : θ x ∉ T := fun ht => by
    have h₁ := hT _ (subset_neighborhood T ht)
    rw [mirror_zero] at h₁
    omega
  have h₁ (i : Fin n) : fillRegion T σ η (w i) = σ (w i) := by simp [fillRegion,hwT i]
  have h₂ (i : Fin n) : fillRegion T σ η (θ (w i)) = σ (θ (w i)) := by
    simp [fillRegion,hneg (hw i)]
  have h₃ : G (fillRegion T σ η ∘ θ) = G (σ ∘ θ) := hGs fun x hx => by
    have : θ x ∉ T := hneg (hT x (Finset.mem_coe.mp hx))
    simp [fillRegion,this]
  simp only [h₁,h₂,h₃]

/-- Both copies of the local observable can be replaced by their conditional mean. -/
private theorem square_word (b : Length.Band) (hW : Continuous W) (hWs : DependsOn W (T : Set Site))
    (l : Fin n → Fin 2) (hT : ∀ x ∈ neighborhood T, x 0 < 0) (hw : ∀ i, w i 0 < 0)
    (hwT : ∀ i, w i ∉ T) : square b (fun σ => W σ * ∏ i, (σ (w i)).val (l i)) =
      ∫ σ, project b T W σ * ((∏ i, (σ (w i)).val (l i)) *
        (project b T W (σ ∘ θ) * ∏ i, (σ (θ (w i))).val (l i))) ∂(XY.freeState b).toMeasure := by
  have hr : Continuous fun σ : Ω => σ ∘ θ := continuous_pi fun x => continuous_apply _
  have hV := project_continuous b T hW
  have h₁ := update_word b hW l hT hw hwT hW
    (hWs.mono (Finset.coe_subset.mpr (subset_neighborhood T)))
  have h₂ := update_word b hW l hT hw hwT hV (project_depends b T hW hWs)
  refine Eq.trans ?_ (h₁.trans (Eq.trans ?_ h₂))
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    change W σ * (∏ i, (σ (w i)).val (l i)) * (W (σ ∘ θ) * ∏ i, (σ (θ (w i))).val (l i)) = _
    ring
  · refine (Plate.Lattice.integral_reflect b (hV.mul ((word_continuous l w).mul
      ((hW.comp hr).mul (word_continuous l fun i => θ (w i)))))).symm.trans ?_
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h : (σ ∘ θ) ∘ θ = σ := funext fun x => congrArg σ (mirror_twice x)
    change project b T W (σ ∘ θ) * ((∏ i, (σ (θ (w i))).val (l i)) *
      (W ((σ ∘ θ) ∘ θ) * ∏ i, (σ (θ (θ (w i)))).val (l i))) = _
    rw [h]
    simp only [mirror_twice]
    ring

private theorem mirror_word (q : Fin (n+n) → Fin 2) (l : Fin n → Fin 2) (hq : q = Fin.append l l)
    (w : Fin n → Site) (σ : Ω) :
    (∏ k : Fin (n+n), (σ (Fin.append w (fun i => θ (w i)) k)).val (q k)) =
      (∏ i, (σ (w i)).val (l i)) * ∏ i, (σ (θ (w i))).val (l i) := by
  subst hq
  rw [Fin.prod_univ_add]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ => congrArg₂ (fun (x : Site) (c : Fin 2) => (σ x).val c)
      (Fin.append_left _ _ i) (Fin.append_left _ _ i))
    (Finset.prod_congr rfl fun i _ => congrArg₂ (fun (x : Site) (c : Fin 2) => (σ x).val c)
      (Fin.append_right _ _ i) (Fin.append_right _ _ i))

/-- The reflected square of a local observable with distant spins. -/
theorem word_second : ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : Length.Band) (d : ℕ), 1 ≤ d →
    (8:ℝ) * d * m b ≤ 1 → ∀ (n : ℕ) (l : Fin n → Fin 2) (w : Fin n → Site) (T : Finset Site)
      (W : Ω → ℝ), Continuous W → DependsOn W (T : Set Site) →
      (∀ x ∈ neighborhood T, x 0 < 0) → (∀ i, ∀ x ∈ move (w i) (box (d+1)), x 0 < 0) →
      (∀ i, Disjoint (move (w i) (box d)) (neighborhood T)) →
      (∀ j k, j ≠ k → Disjoint (move (w j) (box d)) (move (w k) (box (d+1)))) →
      square b (fun σ => W σ * ∏ i, (σ (w i)).val (l i)) ≤
        (K * leg (XY.freeState b) d)^(n+n) *
          ∫ σ, (project b T W σ)^2 ∂(XY.freeState b).toMeasure := by
  obtain ⟨K,hK,h⟩ := outer_bound
  refine ⟨K,hK,?_⟩
  intro b d hd hm n l w T W hW hWs hT hw hs hp
  have hr : Continuous fun σ : Ω => σ ∘ θ := continuous_pi fun x => continuous_apply _
  have hV := project_continuous b T hW
  have hself (c : Site) (r : ℕ) : c ∈ move c (box r) :=
    StatisticalMechanics.Stiffness.Geometry.mem_move_box.mpr fun j => by simp
  have hle (c : Site) : move c (box d) ⊆ move c (box (d+1)) := fun x hx =>
    StatisticalMechanics.Stiffness.Geometry.mem_move_box.mpr fun j =>
      (StatisticalMechanics.Stiffness.Geometry.mem_move_box.mp hx j).trans (by push_cast; omega)
  have hneg (i) {x : Site} (hx : x ∈ move (w i) (box d)) : x 0 < 0 := hw i x (hle _ hx)
  have hpos (i) {x : Site} (hx : x ∈ move (θ (w i)) (box (d+1))) : 0 < x 0 := by
    have := hw i _ ((mirror_ball (w i) x (d+1)).mp hx)
    rw [mirror_zero] at this
    omega
  rw [square_word b hW hWs l hT (fun i => hneg i (hself _ _)) fun i hi =>
    Finset.disjoint_left.mp (hs i) (hself _ _) (subset_neighborhood T hi)]
  let V := project b T W
  let N := neighborhood T
  let A := N ∪ N.image θ
  have hA : DependsOn (fun σ : Ω => V σ * V (σ ∘ θ)) (A : Set Site) := fun σ τ he => by
    have h₁ := project_depends b T hW hWs
    exact congrArg₂ (· * ·) (h₁ fun x hx => he x (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_coe.mp hx)))) (h₁ fun x hx => he (θ x)
        (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_coe.mp hx)))))
  have hsep (i) : Disjoint (move (w i) (box d)) A ∧ Disjoint (move (θ (w i)) (box d)) A := by
    constructor
    · refine Finset.disjoint_union_right.mpr ⟨hs i,Finset.disjoint_left.mpr fun x hx hi => ?_⟩
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
      have h₁ := hneg i hx
      have h₂ := hT y hy
      rw [mirror_zero] at h₁
      omega
    · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun x hx hi => ?_,
        Finset.disjoint_left.mpr fun x hx hi => ?_⟩
      · have h₁ := hpos i (hle _ hx)
        have h₂ := hT x hi
        omega
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
        rw [mirror_ball,mirror_twice] at hx
        exact Finset.disjoint_left.mp (hs i) hx hy
  have hmain := h b d hd hm (n+n) (Fin.append l l) (Fin.append w fun i => θ (w i)) A
    (fun σ => V σ * V (σ ∘ θ)) (hV.mul (hV.comp hr)) hA
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · rw [Fin.append_left]
        exact (hsep i).1
      · rw [Fin.append_right]
        exact (hsep i).2)
    (fun j k => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
        simp only [Fin.append_left,Fin.append_right] <;> intro hjk
      · exact (hp j k fun he => hjk (by rw [he])).mono_right (Gaussian.Read.neighbor _ _)
      · refine (Finset.disjoint_left.mpr fun x hx hi => ?_).mono_right (Gaussian.Read.neighbor _ _)
        have h₁ := hneg j hx
        have h₂ := hpos k hi
        omega
      · refine (Finset.disjoint_left.mpr fun x hx hi => ?_).mono_right (Gaussian.Read.neighbor _ _)
        have h₁ := hpos j (hle _ hx)
        have h₂ := hw k x hi
        omega
      · refine (Finset.disjoint_left.mpr fun x hx hi => ?_).mono_right (Gaussian.Read.neighbor _ _)
        rw [mirror_ball] at hx hi
        exact Finset.disjoint_left.mp (hp j k fun he => hjk (by rw [he])) hx hi)
  have hint {F : Ω → ℝ} (hF : Continuous F) : Integrable F (XY.freeState b).toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsq : (∫ σ, |V σ * V (σ ∘ θ)| ∂(XY.freeState b).toMeasure) ≤
      ∫ σ, (V σ)^2 ∂(XY.freeState b).toMeasure := by
    have h₁ : (∫ σ, (V (σ ∘ θ))^2 ∂(XY.freeState b).toMeasure) =
        ∫ σ, (V σ)^2 ∂(XY.freeState b).toMeasure :=
      Plate.Lattice.integral_reflect b (hV.pow 2)
    have h₂ : (∫ σ, |V σ * V (σ ∘ θ)| ∂(XY.freeState b).toMeasure) ≤
        ∫ σ, ((1/2) * (V σ)^2 + (1/2) * (V (σ ∘ θ))^2) ∂(XY.freeState b).toMeasure := by
      refine integral_mono (hint (hV.mul (hV.comp hr)).abs)
        (((hint (hV.pow 2)).const_mul _).add ((hint ((hV.comp hr).pow 2)).const_mul _))
          fun σ => ?_
      change |V σ * V (σ ∘ θ)| ≤ (1/2) * (V σ)^2 + (1/2) * (V (σ ∘ θ))^2
      rw [abs_mul]
      nlinarith [sq_nonneg (|V σ| - |V (σ ∘ θ)|),sq_abs (V σ),sq_abs (V (σ ∘ θ))]
    have h₃ := integral_add (f := fun σ => (1/2) * (V σ)^2) (g := fun σ => (1/2) * (V (σ ∘ θ))^2)
      ((hint (hV.pow 2)).const_mul _) ((hint ((hV.comp hr).pow 2)).const_mul _)
    refine h₂.trans_eq (h₃.trans ?_)
    rw [integral_const_mul,integral_const_mul,h₁]
    ring
  refine le_trans (le_abs_self _) (le_trans (le_of_eq (congrArg abs ?_)) (hmain.trans
    (mul_le_mul_of_nonneg_left hsq (pow_nonneg (mul_nonneg (zero_le_one.trans hK)
      (Real.sqrt_nonneg _)) _))))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  refine Eq.trans ?_ (congrArg (V σ * V (σ ∘ θ) * ·) (mirror_word _ l rfl w σ).symm)
  dsimp only
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
end
