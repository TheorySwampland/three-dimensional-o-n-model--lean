module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moment.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction

/-! A local projection before combining the cells, in every row. Projecting
the normalized sum at twice its support radius gives a first absolute
moment independent of the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moment

open Critical hiding cross
open MeasureTheory Filter
open Stress Stress.Fixed.Construction.Displacement
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.Displacement.Posterior (Local total total_local size size_pos
  normalized reading grow factor factor_pos reach reach_le spending spending_pos power_twice magnitude)
open Bond.Single.History.Moment (source_local)
open Detect (Coupling freeCube prediction prediction_wall prediction_smul prediction_nonneg
  prediction_le_integral gibbsAverage gibbsAverage_tower bounded_update)
open Detect.Displacement.Report (wall)
open Detect.Displacement.Posterior (Costs normMoment normMoment_nonneg normMoment_smul power_wall
  Band level level_le wall_linear wall_coeff normalized_grow)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {β : ℝ}

theorem push_tower {X : Observable} {r s R : ℕ} {x : Site} (hX : IsBoundedObservable X)
    (hx : x ∈ box s) (hs : r + s ≤ R) (hr : 0 < r) :
    wall β R (shift x (wall β r X)) = wall β R (shift x X) := by
  have he : shift x (wall β r X) =
      gibbsAverage β (StatisticalMechanics.move x (box (r-1))) (shift x X) :=
    funext fun σ => (average_translate hX.1 x (box (r-1)) σ).symm
  have hm : StatisticalMechanics.move x (box (r-1)) ⊆ box (R-1) := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
    exact Cut.box_subset (show s + (r-1) ≤ R-1 by omega)
      (Stress.Fixed.Construction.Displacement.add_mem hx hu)
  rw [he]
  exact gibbsAverage_tower hm (hX.translate x)

theorem prediction_sum {ι : Type} (T : Finset ι) {F : ι → Observable}
    (h : ∀ i ∈ T, IsBoundedObservable (F i)) (r : ℕ) :
    prediction β (∑ i ∈ T, F i) r ≤ ∑ i ∈ T, prediction β (F i) r := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp [prediction,gibbsAverage]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have hb : IsBoundedObservable (∑ j ∈ T, F j) := by
      choose! B hB using fun j hj => (h j (Finset.mem_insert_of_mem hj)).2
      refine ⟨?_,∑ j ∈ T, B j,fun σ => ?_⟩
      · rw [Finset.sum_fn]
        exact Finset.measurable_sum _ fun j hj => (h j (Finset.mem_insert_of_mem hj)).1
      rw [Finset.sum_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => hB j hj σ)
    exact (Detect.prediction_add_le (h i (Finset.mem_insert_self _ _)) hb r).trans
      (add_le_add_right (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) _)

variable {ι : Type} [Fintype ι] {c : ι → Site} {X : Observable}
variable {r s b : ℕ} {ρ K C A : ℝ} {x : Site}

theorem translated_prediction [Coupling β] (h : Costs β b C A) (hb : b ≤ s)
    (hx : x ∈ box s) (hX : Local s X) :
    prediction β (shift x X) (2*s) ≤ C * prediction β X s := by
  have hs : 0 < s := by have := h.lower; omega
  have hx' : x ∈ box (2*s) := Cut.box_subset (by omega) hx
  have Y : IsBoundedObservable (shift x (wall β s X)) := (Detect.Displacement.Posterior.Local.wall (β := β) hX hs).bounded.translate x
  have V : IsBoundedObservable (shift x X) := hX.bounded.translate x
  have he : prediction β (shift x X) (2*s) = prediction β (shift x (wall β s X)) (2*s) := by
    rw [prediction_wall V.1, prediction_wall Y.1]
    exact congrArg (fun Z : Observable => ∫ σ, |Z σ| ∂(freeCube β (2*s)).toMeasure)
      (push_tower hX.bounded hx (by omega : s+s ≤ 2*s) hs).symm
  rw [he, prediction_wall hX.bounded.1]
  exact (prediction_le_integral (by omega : 0 < 2*s) Y.1 (Y.integrable _)).trans
    (h.one hb le_rfl hx' (Detect.Displacement.Posterior.Local.wall (β := β) hX hs))

theorem first [Coupling β] [Nonempty ι] (h : Costs β b C A) (hb : b ≤ r) (hs : r ≤ s)
    (hX : Local r X) (hp : prediction β X s ≤ K * ((r:ℝ)/s)^ρ)
    (hc : ∀ i, c i ∈ box (s-r)) {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    normMoment β (2*s) 1 (wall β (2*s) (normalized ρ r s c X w)) ≤ C*K := by
  have hr : 0 < r := by have := h.lower; omega
  have hn := size_pos (ι := ι) ρ hr (hr.trans_le hs)
  have hl := source_local hX hs hc ρ w
  have he : normMoment β (2*s) 1 (wall β (2*s) (normalized ρ r s c X w)) =
      prediction β (normalized ρ r s c X w) (2*s) := by
    simp only [normMoment, pow_one, prediction_wall hl.bounded.1, wall]
  rw [he, normalized, prediction_smul, abs_of_pos (inv_pos.mpr hn), inv_mul_le_iff₀ hn]
  refine (prediction_sum Finset.univ (F := fun i => w i • shift (c i) X)
    (fun _ _ => (hX.bounded.translate _).smul _) _).trans ?_
  calc
    _ ≤ ∑ _i : ι, C * (K * ((r:ℝ)/s)^ρ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [prediction_smul]
      refine (mul_le_of_le_one_left (prediction_nonneg _ _) (hw i)).trans ?_
      exact (translated_prediction h (hb.trans hs)
        (Cut.box_subset (Nat.sub_le _ _) (hc i)) (hX.mono hs)).trans
          (mul_le_mul_of_nonneg_left hp h.pos.le)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, size]; ring

open Stress.Fixed.Construction.Displacement.Odd (width cell)

variable {q d : ℕ} {U : ℝ}

structure WallGrid (β ρ U : ℝ) (q r s : ℕ) (c : ι → Site) (X : Observable) : Prop where
  radius : r ≤ s
  centers : ∀ i, c i ∈ box (s-r)
  high : ∀ w : ι → ℝ, (∀ i, |w i| ≤ 1) →
    normMoment β (2*s) (q+1) (wall β (2*s) (normalized ρ r s c X w)) ≤ U

theorem WallGrid.beginning (hX : Local r X) (hr : 0 < r) (hk : ∀ σ, |X σ| ≤ K)
    (hu : K^(q+1) ≤ U) (ρ : ℝ) :
    WallGrid β ρ U q r r (fun _ : Unit => 0) X := by
  refine ⟨le_rfl,fun _ => Stress.Fixed.Construction.Displacement.origin_mem _,fun w hw => ?_⟩
  have h₀ : size Unit ρ r r = 1 := by
    simp [size, div_self (Nat.cast_ne_zero.mpr hr.ne' : (r:ℝ) ≠ 0)]
  rw [normalized, h₀, inv_one, one_smul, reading, Fintype.sum_unique,
    QFTInfra.LatticeMaximalCorrelation.shift_zero]
  refine (project (by omega : 0 < 2*r) (hX.bounded.smul _) q).trans ?_
  rw [normMoment_smul]
  refine (mul_le_of_le_one_left (normMoment_nonneg _ _ _)
    (pow_le_one₀ (abs_nonneg _) (hw _))).trans ?_
  have he := integral_mono (Detect.Displacement.Posterior.Local.int_pow (β := β) hX (2*r) (q+1))
    (integrable_const (μ := (freeCube β (2*r)).toMeasure) (K^(q+1)))
    (fun σ => pow_le_pow_left₀ (abs_nonneg _) (hk σ) (q+1))
  rw [integral_const, probReal_univ, one_smul] at he
  exact he.trans hu

theorem WallGrid.next_center (h : WallGrid β ρ U q r s c X) (d : ℕ) (i : ↥(box d) × ι) :
    grow d s c i ∈ box (width d * s - r) := by
  have hs := h.radius
  have hd := Stress.Fixed.Construction.Displacement.Odd.radius_bound d s
  exact Cut.box_subset (show Stress.Fixed.Construction.Displacement.Odd.reach d s + (s-r) ≤ width d * s - r by omega)
    (Stress.Fixed.Construction.Displacement.add_mem (Stress.Fixed.Construction.Displacement.Odd.cell_inside s i.1.property) (h.centers i.2))

theorem wall_total {F : ι → Observable} (hF : ∀ i, IsBoundedObservable (F i)) (s : ℕ) (ω) :
    wall β s (total c F) ω = ∑ i, wall β s (shift (c i) (F i)) ω := by
  simpa only [total, one_smul, one_mul] using
    wall_linear (F := fun i => shift (c i) (F i)) s (fun i => (hF i).translate _) (fun _ => 1) ω

theorem refine_wall {F : ↥(box d) → Observable} (hF : ∀ i, Local s (F i)) (hs : 0 < s) :
    let x := fun i : ↥(box d) => cell s i.val
    wall β (2*(width d*s)) (total x F) =
      wall β (2*(width d*s)) (total x (fun i => wall β (2*s) (F i))) := by
  intro x
  have hm := Nat.mul_le_mul_right s (Stress.Fixed.Construction.Displacement.Odd.width_ge d)
  have hw (i) := (Detect.Displacement.Posterior.Local.wall (β := β) ((hF i).mono (show s ≤ 2*s by omega)) (by omega)).bounded
  funext ω
  rw [wall_total (fun i => (hF i).bounded), wall_total hw]
  exact Finset.sum_congr rfl fun i _ => congrFun
    (push_tower (hF i).bounded (Stress.Fixed.Construction.Displacement.Odd.cell_mem s i.property)
      (by omega : 2*s + width d*s ≤ 2*(width d*s)) (by omega)).symm ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moment
end
