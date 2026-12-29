module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! A state with the homogeneous specification inside one region and an
arbitrary exterior. Updates inside the region are exact and separated
boxes are compared with free cubes. The row and the compact table both
have this form, so one product bound serves for them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (gibbsAverage freeCube prediction gibbsAverage_finite bounded_update wall_dependsOn)
open Dose.Prediction (Clear Apart)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

/-- Comparison of separated boxes inside V with free cubes. -/
def Products (b : ℝ) (V : Finset Site) (C : ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] (z : I → Site) (r : I → ℕ), (∀ i, 0 < r i) →
    Apart z r → (∀ i, move (z i) (box (4 * r i)) ⊆ V) →
    ∀ F : I → Observable, (∀ i, IsBoundedObservable (F i)) →
      (∀ i, DependsOn (F i) (box (r i) : Set Site)) →
      (∫ σ, ∏ i, |F i (moveSpin (z i) σ)| ∂μ.toMeasure) ≤
        ∏ i, C * ∫ σ, |F i σ| ∂(freeCube b (r i)).toMeasure

structure Interior (b : ℝ) (V : Finset Site) (C : ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) : Prop where
  update : ∀ Λ ⊆ V, ∀ X H : Observable, IsBoundedObservable X → IsBoundedObservable H →
    (∀ σ η, H (fillRegion Λ σ η) = H σ) →
      (∫ σ, gibbsAverage b Λ X σ * H σ ∂μ.toMeasure) = ∫ σ, X σ * H σ ∂μ.toMeasure
  product : Products b V C μ

variable {b C : ℝ} {V : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration 2)}

/-- The update of a translated observable. -/
theorem average_translate {X : Observable} (hX : Measurable X) (a : Site) (Λ : Finset Site)
    (σ : SpinConfiguration 2) :
    gibbsAverage b (move a Λ) (fun τ => X (moveSpin a τ)) σ =
      gibbsAverage b Λ X (moveSpin a σ) := by
  change gibbsAverage b (move a Λ) (X ∘ shift a) σ = gibbsAverage b Λ X (shift a σ)
  rw [gibbsAverage_finite (hX.comp (continuous_shift a).measurable),gibbsAverage_finite hX]
  unfold finiteExpectation
  dsimp only
  rw [← integral_movePattern a Λ,← integral_movePattern a Λ
    (ONModel3D.weight b (move a Λ) (fun x => (σ x).val))]
  simp only [Function.comp_apply,shift_fill,weight_move]

variable {I : Type} [Fintype I] [DecidableEq I] {z : I → Site} {r : I → ℕ}
    {F : I → Observable} {s : Finset I}

/-- Some of the factors replaced by their predictions on the walls. -/
def walls (b : ℝ) (r : I → ℕ) (F : I → Observable) (s : Finset I) (i : I) : Observable :=
  if i ∈ s then gibbsAverage b (box (r i - 1)) (F i) else F i

omit [Fintype I] in
theorem walls_bounded (hF : ∀ i, IsBoundedObservable (F i)) (i : I) :
    IsBoundedObservable (walls b r F s i) := by
  unfold walls
  split
  · exact bounded_update (hF i) _
  exact hF i

omit [Fintype I] in
theorem walls_depends (hr : ∀ i, 0 < r i) (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (r i) : Set Site)) (i : I) :
    DependsOn (walls b r F s i) (box (r i) : Set Site) := by
  unfold walls
  split
  · exact (wall_dependsOn (hr i) (hF i).1 (hd i)).mono (coe_subset.mpr sdiff_subset)
  exact hd i

private theorem spectator (hz : Clear z r univ) (i : I)
    (hd : ∀ i, DependsOn (F i) (box (r i) : Set Site)) (σ : SpinConfiguration 2)
    (η : Pattern 2 (move (z i) (box (r i - 1)))) :
    (∏ j ∈ univ.erase i, F j (moveSpin (z j) (fillRegion _ σ η))) =
      ∏ j ∈ univ.erase i, F j (moveSpin (z j) σ) := by
  refine prod_congr rfl fun j hj => hd j fun u hu => ?_
  have hu' : u ∈ box (max 1 (r j)) := by
    rwa [max_eq_right (show 1 ≤ r j from (hz j (mem_univ j)).1)]
  have hn := hz.remote (mem_univ i) (ne_of_mem_erase hj).symm hu'
  have hn' : z j + u ∉ move (z i) (box (r i - 1)) := by
    intro h
    apply hn
    exact (mem_move (z i) _).mp (by simpa using h)
  change fillRegion _ σ η (z j + u) = σ (z j + u)
  exact dite_eq_right hn'

private theorem rest (z : I → Site) (hF : ∀ i, IsBoundedObservable (F i)) (i : I) :
    IsBoundedObservable (fun σ => ∏ j ∈ univ.erase i, F j (moveSpin (z j) σ)) := by
  choose b hb using fun j => (hF j).2
  exact ⟨measurable_fun_prod _ (fun j _ => ((hF j).translate _).1),
    ∏ j ∈ univ.erase i, b j,fun σ => by
      rw [abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hb j _⟩

theorem Interior.integral_walls (h : Interior b V C μ) (hz : Clear z r univ)
    (hV : ∀ i, move (z i) (box (4 * r i)) ⊆ V) (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (r i) : Set Site)) (s : Finset I) :
    (∫ σ, ∏ i, F i (moveSpin (z i) σ) ∂μ.toMeasure) =
      ∫ σ, ∏ i, walls b r F s i (moveSpin (z i) σ) ∂μ.toMeasure := by
  have hr (i) : 0 < r i := (hz i (mem_univ i)).1
  induction s using Finset.induction_on with
  | empty => simp [walls]
  | @insert i s hi ih =>
    have hb := walls_bounded (b := b) (r := r) (s := s) hF
    have hx : walls b r F s i = F i := ite_eq_right hi
    have hΛ : move (z i) (box (r i - 1)) ⊆ V :=
      (map_subset_map.mpr (Cut.box_subset (by omega))).trans (hV i)
    have he := h.update _ hΛ (fun σ => F i (moveSpin (z i) σ)) _ ((hF i).translate _)
      (rest z hb i) (spectator hz i (walls_depends hr hF hd))
    simp only [average_translate (hF i).1] at he
    have hw (σ) : (∏ j ∈ univ.erase i, walls b r F (insert i s) j (moveSpin (z j) σ)) =
        ∏ j ∈ univ.erase i, walls b r F s j (moveSpin (z j) σ) :=
      prod_congr rfl fun j hj => by simp [walls,ne_of_mem_erase hj]
    rw [ih]
    simp_rw [← mul_prod_erase _ _ (mem_univ i),hw,hx,
      show walls b r F (insert i s) i = gibbsAverage b (box (r i - 1)) (F i)
        from ite_eq_left (mem_insert_self i s)]
    exact he.symm

/-- Signed products are bounded by the predictions of the factors. -/
theorem Interior.bound (h : Interior b V C μ) (hz : Clear z r univ)
    (hV : ∀ i, move (z i) (box (4 * r i)) ⊆ V) (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (r i) : Set Site)) :
    |∫ σ, ∏ i, F i (moveSpin (z i) σ) ∂μ.toMeasure| ≤ ∏ i, C * prediction b (F i) (r i) := by
  have hr (i) : 0 < r i := (hz i (mem_univ i)).1
  have hp : Apart z r := fun i j hij =>
    lt_of_le_of_lt (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      ((hz i (mem_univ i)).2 j hij)
  rw [h.integral_walls hz hV hF hd univ]
  refine abs_integral_le_integral_abs.trans ?_
  simp_rw [abs_prod]
  refine (h.product z r hr hp hV _ (walls_bounded hF) (walls_depends hr hF hd)).trans_eq ?_
  refine prod_congr rfl fun i _ => ?_
  rw [walls,ite_eq_left (mem_univ i)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
