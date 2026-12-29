module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The volume cost of the masked velocity

Outside the deleted boxes the middle-word estimate applies with
the same magnetic radius as the prediction radius. A single physical
length bound controls both polynomial motions and all their marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian QFTInfra.Foundation Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw vector)
open Discrete.Cover (Layout box_le)
open Ward.Detector (point)
open Trace (Motion)
open Stress.Fixed
open Discrete.Cover.Interpolation (point_norm)
open Thermal.Dose.Transport (magnet magnet_pos)
open Finset

variable {ν : Mesh.Grid.Law} {n m H L : ℕ} {x : Fin n → Site}

private theorem mask_size (L m : ℕ) (x : Fin n → Site) (y : Site) :
    |mask L m x y| ≤ 1 + n := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (Contact.cut_nonneg ..)]
    exact Contact.cut_le ..
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ))
    fun k _ => ?_).trans_eq ?_)
  · rw [abs_of_nonneg (Contact.cut_nonneg ..)]
    exact Contact.cut_le ..
  simp

private theorem masked_distance (p : Layout m H L x) (hm : 2 ≤ m) (hh : 512*m ≤ H)
    {y : Site} (hy : mask L (64*m) x y ≠ 0) (i : Fin n) :
    20*(m:ℝ) < ‖y-x i‖ := by
  by_contra! hs
  have hi : y-x i ∈ box (64*m) :=
    mem_box_norm.mpr (hs.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]))
  refine hy ?_
  have he : y-x i ∈ box (H+1) := box_le (by omega) hi
  have hc : y ∈ box L := p.inside he
  rw [mask,Contact.cut_one p.pos hc,sum_eq_single_of_mem i (mem_univ _)]
  · rw [Contact.cut_one (by omega) hi,sub_self]
  exact fun j _ hj => Contact.cut_zero (by omega) fun hu =>
    hj (p.unique (box_le (by omega : 2*(64*m) ≤ H+1) hu) he)

private theorem velocity_le (a : Spacing) (q : Motion) (ha : 1 ≤ a.val * L)
    {y : Site} (hy : y ∈ box (2*L)) : ‖q.field (point a y)‖ ≤ 20 * (a.val * L)^2 := by
  have hu : ‖point a y‖ ≤ 2 * (a.val * L) := by
    rw [point_norm]
    exact (mul_le_mul_of_nonneg_left (mem_box_norm.mp hy) a.property.le).trans_eq
      (by push_cast; ring)
  cases q with
  | dilation =>
    exact hu.trans (by nlinarith only [ha])
  | special =>
    exact (field_bound _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by norm_num : 0 ≤ (5:ℝ))).trans_eq (by ring))

private theorem relative (q : Motion) (a : Spacing) (H r : ℕ) (ha : 1 ≤ a.val*L)
    (hc : ∀ i, x i ∈ box (L/4)) (j : Fin 3) {y : Site} (hy : y ∈ box (2*L)) :
    |q.field (point a y) j - flow H r x (marks q a x) j y| ≤
      240 * (1+n:ℝ) * (a.val * L)^2 := by
  have hv (i) : ‖marks q a x i‖ ≤ 20 * (a.val * L)^2 :=
    velocity_le a q ha (box_le (by omega : L/4 ≤ 2*L) (hc i))
  have he := (norm_le_pi_norm (q.field (point a y)) j).trans (velocity_le a q ha hy)
  rw [Real.norm_eq_abs] at he
  exact (abs_sub _ _).trans ((add_le_add he (flow_bound H r x _ hv j y)).trans
    (by linarith only [sq_nonneg (a.val * L)]))

private theorem volume (hl : 1 ≤ L) (a : Spacing) :
    a.val^3 * ((box (2*L)).card : ℝ) ≤ 125 * (a.val * L)^3 := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card,Nat.cast_pow,← mul_pow,
    show (125:ℝ) = 5^3 by norm_num,← mul_pow]
  refine pow_le_pow_left₀ (by have ha : 0 < a.val := a.property; positivity) ?_ _
  have hh : (((2*(2*L)+1:ℕ)):ℝ) ≤ 5 * (L:ℝ) := by
    exact_mod_cast (by omega : 2*(2*L)+1 ≤ 5*L)
  exact (mul_le_mul_of_nonneg_left hh a.property.le).trans_eq (by ring)

theorem bulk_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {n m H L : ℕ} {U : Raw} {E : ℝ} (l : Fin n → Fin 2) (x : Fin n → Site)
        (q : Motion) (a : Spacing) (r : ℕ),
      2 ≤ m → 512*m ≤ H → 16*H ≤ L → 1 ≤ a.val * L → 0 ≤ E →
      (∀ i, x i ∈ box (L/4)) → (∀ i j, i ≠ j → 4*(H:ℝ) < dist (x i) (x j)) →
      (∀ j, IsBoundedObservable (vector a U j)) →
      (∀ j, DependsOn (vector a U j) (box m : Set Site)) →
      (∀ j, prediction (vector a U j) m ≤ E) →
      |bulk ν q a U l x L (64*m) H r| ≤
        C * (1+n:ℝ)^2 * (a.val*L)^5 * E * (D * magnet ν m)^n := by
  obtain ⟨A,D,hA,hD,hh⟩ := Discrete.Common.middle hν
  refine ⟨125*3*240*A,D,by positivity,hD,?_⟩
  intro n m H L U E l x q a r hm hH hL ha hE hc hs hu hd hp
  have hM := magnet_pos hν (by omega : 0 < m)
  have hv : 0 < a.val := a.property
  have hsep (i j) (he : i ≠ j) : 20*(m:ℝ) < ‖x i-x j‖ := by
    have hz := hs i j he
    rw [dist_eq_norm] at hz
    exact lt_of_le_of_lt (by exact_mod_cast (by omega : 20*m ≤ 4*H)) hz
  have p : Layout m H L x := ⟨by omega,by omega,by omega,by omega,hc,hs⟩
  let B := (1+n:ℝ) * (240*(1+n:ℝ)*(a.val*L)^2) * (A*E*(D*magnet ν m)^n)
  have hB : 0 ≤ B := by unfold B; positivity
  unfold bulk
  rw [abs_mul,abs_of_pos (pow_pos hv 3)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun y hy => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (g := fun _ => B) fun j _ => ?_))) (pow_pos hv 3).le).trans ?_
  · by_cases hz : mask L (64*m) x y = 0
    · simpa only [hz,zero_mul,abs_zero] using hB
    have ht := hh hm le_rfl hsep (masked_distance p hm hH hz) (hu j) (hd j) l
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (mask_size ..) (relative q a H r ha hc j hy)
      (abs_nonneg _) (by positivity)) (ht.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hp j) hA.le) (by positivity))) (abs_nonneg _) (by positivity)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (volume (by omega) a)
    (mul_nonneg (Nat.cast_nonneg _) hB)).trans_eq ?_
  unfold B
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
