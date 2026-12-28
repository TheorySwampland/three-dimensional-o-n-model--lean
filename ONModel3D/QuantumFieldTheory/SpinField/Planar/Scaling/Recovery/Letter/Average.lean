module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Coordinate

/-! For fixed spins, a local error uses only the private letters in
the three-neighborhood. Its average therefore still reads only spins
in the four-neighborhood, and errors at separated sites factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor

open MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (tile width ball center)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L n : ℕ} (P : Sensor A c L)

def average (n : ℕ) (v : Site) (σ : Ω) : ℝ :=
  ∫ y, P.localError v y σ ∂P.draw n σ

omit [MeasurableSingletonClass A] in
theorem average_nonneg (n : ℕ) (v : Site) (σ : Ω) :
    0 ≤ P.average n v σ :=
  integral_nonneg fun _ => (P.localError_mem ..).1

theorem average_test (n : ℕ) (v : Site) : Gap.Report.Test (P.average n v) 1 := by
  refine ⟨?_,fun σ => ?_⟩
  · unfold average
    simp_rw [P.integral_draw]
    exact Finset.measurable_sum _ fun y _ =>
      (P.weight_test y).1.mul (P.localError_test v y).1
  · have ht : Gap.Report.Test (fun y : Word A n => P.localError v y σ) 1 :=
      ⟨measurable_of_finite _,fun y => (P.localError_test v y).2 σ⟩
    exact ht.mean _

omit [MeasurableSingletonClass A] in
theorem marginal (n : ℕ) (v : Site) {σ τ : Ω}
    (h : ∀ x ∈ ball c L v 4, σ x = τ x) :
    (P.draw n σ).map (rows n v).restrict = (P.draw n τ).map (rows n v).restrict := by
  have he (i : ↥(rows n v)) : P.read σ i.val.val = P.read τ i.val.val := by
    ext b
    apply P.support i.val.val b
    intro x hx
    apply h
    rw [Block.mem_ball,Block.mem_tile.mp hx]
    exact Finset.map_subset_map.mpr (Critical.Cut.box_subset (by decide : 3 ≤ 4))
      (Finset.mem_filter.mp i.property).2
  have hr (x : Ω) : (P.draw n x).map (rows n v).restrict =
      Measure.pi (fun i : ↥(rows n v) => P.coin x i.val.val) := by
    rw [draw,← Measure.infinitePi_eq_pi,Measure.infinitePi_map_restrict]
  rw [hr σ,hr τ]
  exact congrArg Measure.pi (funext fun i => congrArg
    (fun p : UniqueCFT.Report.Law A => UniqueCFT.Observation.finiteLaw p.mass) (he i))

theorem average_support (n : ℕ) (v : Site) :
    DependsOn (P.average n v) (ball c L v 4 : Set Site) := by
  classical
  intro σ τ h
  let J := rows n v
  obtain ⟨a⟩ := (P.read σ v).nonempty
  let extend (w : ↥J → A) (i : ↥(box n)) := if hi : i ∈ J then w ⟨i,hi⟩ else a
  let F (w : ↥J → A) := P.localError v (extend w) σ
  have he (y : Word A n) : F (J.restrict y) = P.localError v y σ := by
    refine congrFun (P.localError_word (v := v) ?_) σ
    intro i hi
    unfold extend
    rw [dite_eq_left (show i ∈ J from hi)]
    rfl
  have hm (x : Ω) :
      (∫ y, P.localError v y σ ∂P.draw n x) = ∫ w, F w ∂(P.draw n x).map J.restrict := by
    rw [integral_map (Finset.measurable_restrict J).aemeasurable
      (measurable_of_finite F).aestronglyMeasurable]
    simp_rw [he]
  have hh : (P.draw n σ).map J.restrict = (P.draw n τ).map J.restrict :=
    P.marginal n v h
  rw [average,average,hm σ,hh,← hm τ]
  exact integral_congr_ae (.of_forall fun y => P.localError_support v y h)

theorem factor (n : ℕ) (σ : Ω) {S : Finset Site}
    (hs : (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖)) :
    (∫ y, ∏ v ∈ S, P.localError v y σ ∂P.draw n σ) =
      ∏ v ∈ S, |P.average n v σ| := by
  let : Inhabited A := ⟨Classical.choice (P.read σ 0).nonempty⟩
  have he : Pairwise fun i j : ↥S => Disjoint (rows n i.val) (rows n j.val) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun k h₁ h₂ => ?_
    have hi := (Block.mem_move_box ..).mp (Finset.mem_filter.mp h₁).2
    have hj := (Block.mem_move_box ..).mp (Finset.mem_filter.mp h₂).2
    have h := hs i.property j.property (fun h => hij (Subtype.ext h))
    rw [norm_sub_rev] at hi
    have hl := norm_sub_le_norm_sub_add_norm_sub i.val k.val j.val
    norm_num at hi hj
    linarith only [h,hi,hj,hl]
  have hI : iIndepFun (fun v : ↥S => fun y : Word A n => P.localError v.val y σ)
      (P.draw n σ) :=
    Block.independent_coordinates (P.independent n σ) _ he (fun _ => measurable_of_finite _)
      fun v _ _ h => congrFun (P.localError_word (v := v.val) h) σ
  simp only [abs_of_nonneg (P.average_nonneg n _ σ),← Finset.prod_coe_sort S]
  exact hI.integral_fun_prod_eq_prod_integral fun _ =>
    (measurable_of_finite _).aestronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor
end
