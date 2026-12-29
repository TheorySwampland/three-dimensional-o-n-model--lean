module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Power

/-! # A local projection before combining the cells

Projecting the normalized sum at twice its support radius gives a
first absolute moment independent of the number of sites.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed
open Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open QFTInfra.LatticeMaximalCorrelation (shift)

open Stress.Fixed.Gap.Screen.Flow (push_tower prediction_sum)

variable {ι : Type} [Fintype ι] {c : ι → Site} {X : Observable}
variable {r s b : ℕ} {ρ K C A : ℝ} {x : Site}

theorem translated_prediction (h : Costs b C A) (hb : b ≤ s)
    (hx : x ∈ box s) (hX : Local s X) :
    prediction (shift x X) (2*s) ≤ C * prediction X s := by
  have hs : 0 < s := by have := h.lower; omega
  have hx' : x ∈ box (2*s) := Cut.box_subset (by omega) hx
  have Y : IsBoundedObservable (shift x (wall s X)) := (hX.wall hs).bounded.translate x
  have V : IsBoundedObservable (shift x X) := hX.bounded.translate x
  have he : prediction (shift x X) (2*s) = prediction (shift x (wall s X)) (2*s) := by
    rw [prediction_wall V.1, prediction_wall Y.1]
    exact congrArg (fun Z : Observable => ∫ σ, |Z σ| ∂(freeCube (2*s)).toMeasure)
      (push_tower hX.bounded hx (by omega : s+s ≤ 2*s) hs).symm
  rw [he, prediction_wall hX.bounded.1]
  exact (prediction_le_integral (by omega : 0 < 2*s) Y.1 (Y.integrable _)).trans
    (h.one hb le_rfl hx' (hX.wall hs))

theorem source_local (hX : Local r X) (hs : r ≤ s) (hc : ∀ i, c i ∈ box (s-r))
    (ρ : ℝ) (w : ι → ℝ) :
    Local s (normalized ρ r s c X w) := by
  refine Local.smul (Local.sum fun i _ => Local.smul ?_ _) _
  exact (hX.translate (hc i)).mono (by omega)

theorem first [Nonempty ι] (h : Costs b C A) (hb : b ≤ r) (hs : r ≤ s)
    (hX : Local r X) (hp : prediction X s ≤ K * ((r:ℝ)/s)^ρ)
    (hc : ∀ i, c i ∈ box (s-r)) {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    normMoment (2*s) 1 (wall (2*s) (normalized ρ r s c X w)) ≤ C*K := by
  have hr : 0 < r := by have := h.lower; omega
  have hn := size_pos (ι := ι) ρ hr (hr.trans_le hs)
  have hl := source_local hX hs hc ρ w
  have he : normMoment (2*s) 1 (wall (2*s) (normalized ρ r s c X w)) =
      prediction (normalized ρ r s c X w) (2*s) := by
    simp only [normMoment, pow_one, prediction_wall hl.bounded.1, wall]
  rw [he, normalized, prediction_smul, abs_of_pos (inv_pos.mpr hn), inv_mul_le_iff₀ hn]
  refine (prediction_sum (F := fun i => w i • shift (c i) X)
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

open Displacement.Odd (width cell)

variable {q d : ℕ} {U : ℝ}

structure WallGrid (ρ U : ℝ) (q r s : ℕ) (c : ι → Site) (X : Observable) : Prop where
  radius : r ≤ s
  centers : ∀ i, c i ∈ box (s-r)
  high : ∀ w : ι → ℝ, (∀ i, |w i| ≤ 1) →
    normMoment (2*s) (q+1) (wall (2*s) (normalized ρ r s c X w)) ≤ U

theorem WallGrid.beginning (hX : Local r X) (hr : 0 < r) (hk : ∀ σ, |X σ| ≤ K)
    (hu : K^(q+1) ≤ U) (ρ : ℝ) :
    WallGrid ρ U q r r (fun _ : Unit => 0) X := by
  refine ⟨le_rfl,fun _ => Displacement.origin_mem _,fun w hw => ?_⟩
  have h₀ : size Unit ρ r r = 1 := by
    simp [size, div_self (Nat.cast_ne_zero.mpr hr.ne' : (r:ℝ) ≠ 0)]
  rw [normalized, h₀, inv_one, one_smul, Displacement.Posterior.reading, Fintype.sum_unique,
    QFTInfra.LatticeMaximalCorrelation.shift_zero]
  refine (project (by omega : 0 < 2*r) (hX.bounded.smul _) q).trans ?_
  rw [normMoment_smul]
  refine (mul_le_of_le_one_left (normMoment_nonneg _ _ _)
    (pow_le_one₀ (abs_nonneg _) (hw _))).trans ?_
  have he := integral_mono (hX.int_pow (2*r) (q+1))
    (integrable_const (μ := (freeCube (2*r)).toMeasure) (K^(q+1)))
    (fun σ => pow_le_pow_left₀ (abs_nonneg _) (hk σ) (q+1))
  rw [integral_const, probReal_univ, one_smul] at he
  exact he.trans hu

theorem WallGrid.next_center (h : WallGrid ρ U q r s c X) (d : ℕ) (i : ↥(box d) × ι) :
    grow d s c i ∈ box (width d * s - r) := by
  have hs := h.radius
  have hd := Displacement.Odd.radius_bound d s
  exact Cut.box_subset (show Displacement.Odd.reach d s + (s-r) ≤ width d * s - r by omega)
    (Displacement.add_mem (Displacement.Odd.cell_inside s i.1.property) (h.centers i.2))

theorem wall_total {F : ι → Observable} (hF : ∀ i, IsBoundedObservable (F i)) (s : ℕ) (ω) :
    wall s (total c F) ω = ∑ i, wall s (shift (c i) (F i)) ω := by
  simpa only [total, one_smul, one_mul] using
    wall_linear (F := fun i => shift (c i) (F i)) s (fun i => (hF i).translate _) (fun _ => 1) ω

theorem refine_wall {F : ↥(box d) → Observable} (hF : ∀ i, Local s (F i)) (hs : 0 < s) :
    let x := fun i : ↥(box d) => cell s i.val
    wall (2*(width d*s)) (total x F) =
      wall (2*(width d*s)) (total x (fun i => wall (2*s) (F i))) := by
  intro x
  have hm := Nat.mul_le_mul_right s (Displacement.Odd.width_ge d)
  have hw (i) := (((hF i).mono (show s ≤ 2*s by omega)).wall (by omega)).bounded
  funext ω
  rw [wall_total (fun i => (hF i).bounded), wall_total hw]
  exact Finset.sum_congr rfl fun i _ => congrFun
    (push_tower (hF i).bounded (Displacement.Odd.cell_mem s i.property)
      (by omega : 2*s + width d*s ≤ 2*(width d*s)) (by omega)).symm ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end
