module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Free
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result

/-!
# Four occupation marks with two ordinary endpoints

At unit radii a balanced table of four double marks splits into two
positive and two negative ones. Conjugating the entire character puts
the distinguished far mark on the positive side. This may interchange
the ordinary endpoints, so both orders enter the estimate.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Exposure

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Sector
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Threshold (betaChi_pos)

variable {ν : State} {x u v : Site} {S Λ : Finset Site} {r l : ℕ} {L : ℝ}

/-- Keep the far mark on the positive side while permuting only the
three near labels. The far mark itself has no separation requirement. -/
private theorem positive {ρ : Slope} (hc : ChargesAt ρ ν x u v S r L)
    (hl : 1 ≤ l) (hr : l ≤ r) {W X Y : List Site}
    (hw : ∀ z ∈ W, z ∈ S) (hd : W.Pairwise fun y z => (l : ℝ) ≤ dist y z)
    (hp : (x :: W).Perm (X ++ Y)) (hX : X.length = 2) (hY : Y.length = 2) (hx : x ∈ X) :
    Dipole.corr ν ((labels X / labels Y)^2 * (evaluation v / evaluation u)) ≤
      L * ((l : ℝ)^(-ρ.val))^3 := by
  have h := List.perm_cons_erase hx
  have hlen := h.length_eq
  rw [hX, List.length_cons] at hlen
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp (show (X.erase x).length = 1 by omega)
  rw [hz] at h
  obtain ⟨y, w, rfl⟩ := List.length_eq_two.mp hY
  have hrest : W.Perm [z, y, w] := (hp.trans (h.append_right _)).cons_inv
  have hm (i) (hi : i ∈ [z, y, w]) := hw i (hrest.mem_iff.mpr hi)
  have hsep := hrest.pairwise hd (fun h => by rw [dist_comm]; exact h)
  obtain ⟨hz', hy'⟩ := List.pairwise_cons.mp hsep
  have he : labels X = labels [x,z] := (h.map evaluation).prod_eq
  rw [he]
  simp only [labels_cons, labels_nil, mul_one]
  exact hc l hl hr y (hm _ (by simp)) z (hm _ (by simp)) w (hm _ (by simp))
    (by rw [dist_comm]; exact hz' _ (by simp))
    ((List.pairwise_cons.mp hy').1 _ (by simp)) (hz' _ (by simp))

private theorem balanced {ρ : Slope} (hc : ChargesAt ρ ν x u v S r L) (hc' : ChargesAt ρ ν x v u S r L)
    (hl : 1 ≤ l) (hr : l ≤ r) {W X Y : List Site}
    (hw : ∀ z ∈ W, z ∈ S) (hd : W.Pairwise fun y z => (l : ℝ) ≤ dist y z)
    (hp : (x :: W).Perm (X ++ Y)) (hX : X.length = 2) (hY : Y.length = 2) :
    Dipole.corr ν ((labels X / labels Y)^2 * (evaluation v / evaluation u)) ≤
      L * ((l : ℝ)^(-ρ.val))^3 := by
  rcases List.mem_append.mp (hp.mem_iff.mp List.mem_cons_self) with hx | hx
  · exact positive hc hl hr hw hd hp hX hY hx
  rw [← Dipole.corr_inv, mul_inv, ← inv_pow, inv_div, inv_div]
  exact positive hc' hl hr hw hd (hp.trans List.perm_append_comm) hY hX hx

/-- With an even number of marks the same-sign ordinary endpoints give
zero. For four marks every remaining orientation has two labels of each sign. -/
private theorem fourth {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (a b : I) (w : List I) (hw : w.length = 4) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ X Y : List I, w.Perm (X ++ Y) → X.length = 2 → Y.length = 2 →
      XY.fourier g.charge g.coupling ((labels X / labels Y)^2 * (evaluation b / evaluation a)) ≤ B) :
    (∫ s, (w.map fun i => time i s).prod ∂Occupation.law g a b) ≤ B := by
  refine (product_le g a b w).trans ((div_le_iff₀ (vacuum_pos _ _)).mpr ?_)
  rw [Occupation.moment, active, ContinuousMap.add_apply, zero_add]
  have hz : marked g w (Occupation.unit b + Occupation.unit a) 0 1 ≤ 0 := by
    refine marked_bound g w _ _ le_rfl fun X Y hp he => ?_
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_unit, Pi.zero_apply,
      Finset.sum_const_zero] at he
    have ht := hp.length_eq
    rw [hw, List.length_append] at ht
    omega
  refine add_le_of_nonpos_of_le hz ?_
  refine marked_bound g w _ _ (mul_nonneg hb (vacuum_pos g 1).le) fun X Y hp he => ?_
  rw [sum_unit, sum_unit] at he
  have ht := hp.length_eq
  rw [hw, List.length_append] at ht
  have hxy := h X Y hp (by omega) (by omega)
  change tagged g 1 _ _ ≤ _
  rw [tagged_eq, residual_one, Current.monomial_mul, Current.monomial_mul,
    charge_unit, charge_unit, charge_counts, charge_counts, mul_comm B]
  rw [div_pow, mul_comm (_ / _), div_mul_div_comm] at hxy
  exact mul_le_mul_of_nonneg_left hxy (vacuum_pos g 1).le

local notation "G" => freeGraph betaChi_pos.le Λ

/-- Pass from the finite bridge to the charge bounds in the fixed free
state before estimating any occupation probabilities. -/
theorem four_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (a b d : ↥Λ)
    (hL : 0 ≤ L) (hc : ChargesAt ρ ν d.val a.val b.val S r L)
    (hc' : ChargesAt ρ ν d.val b.val a.val S r L) (hl : 1 ≤ l) (hr : l ≤ r)
    (t : Fin 3 → ↥Λ) (ht : ∀ i, (t i).val ∈ S)
    (hd : Pairwise fun i j => (l : ℝ) ≤ dist (t i).val (t j).val) :
    (∫ s, time d s * ∏ i, time (t i) s ∂Occupation.law G a b) ≤
      L * ((l : ℝ)^(-ρ.val))^3 := by
  have hw (i) (hi : i ∈ List.ofFn (fun j => (t j).val)) : i ∈ S := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact ht j
  have hp : (List.ofFn (fun j => (t j).val)).Pairwise fun y z => (l : ℝ) ≤ dist y z :=
    List.pairwise_ofFn.mpr fun _ _ hij => hd hij.ne
  suffices (∫ s, ((d :: List.ofFn t).map fun i => time i s).prod ∂Occupation.law G a b) ≤
      L * ((l : ℝ)^(-ρ.val))^3 by
    simpa only [List.map_cons, List.prod_cons, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply] using this
  refine fourth G a b _ (by simp) (by positivity) fun X Y h hX hY => (full hν _).trans ?_
  rw [map_mul, map_pow, map_div, relabel_labels, relabel_labels, map_div,
    relabel_evaluation, relabel_evaluation]
  have hv := h.map Subtype.val
  rw [List.map_cons, List.map_ofFn, List.map_append] at hv
  exact balanced hc hc' hl hr hw hp hv (by rwa [List.length_map]) (by rwa [List.length_map])

theorem four (hν : IsFreeBoundaryState betaChi ν) (a b d : ↥Λ)
    (hL : 0 ≤ L) (hc : Charges ν d.val a.val b.val S r L)
    (hc' : Charges ν d.val b.val a.val S r L) (hl : 1 ≤ l) (hr : l ≤ r)
    (t : Fin 3 → ↥Λ) (ht : ∀ i, (t i).val ∈ S)
    (hd : Pairwise fun i j => (l : ℝ) ≤ dist (t i).val (t j).val) :
    (∫ s, time d s * ∏ i, time (t i) s ∂Occupation.law G a b) ≤
      L * ((l : ℝ)^(-(7/4 : ℝ)))^3 :=
  four_at Slope.base hν a b d hL hc hc' hl hr t ht hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Exposure
end
