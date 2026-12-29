module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Stage
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Front

/-! A contribution sensed by the previous prefix can be computed
with the untouched tail still inside the graph. Translate its sum to
the adaptive test at the first mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus)
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open NonGaussian.Long.Cone.Order
open Current.Twist.Row.Aperture.Late (supported tube tube_seen integrate_act)
variable {N i j : ℕ} {V : Annulus}

def covered (V : Annulus) (i j : ℕ) (x y b : ↥(box N)) : Reading ↥(box N) :=
  fun s => if y ∈ tube V i j s then
    ENNReal.ofReal (pairResponse (Clock.graph τ N) s x b y / 2) * Z (Clock.graph τ N) s else 0

theorem measurable_covered (V : Annulus) (i j : ℕ) (x y b : ↥(box N)) :
    Measurable (covered τ V i j x y b) :=
  Measurable.ite (tube_seen V i j y)
    (((continuous_pairResponse _ _ _ _).div_const 2).measurable.ennreal_ofReal.mul (measurable_Z _))
    measurable_const

def front (V : Annulus) (i j N : ℕ) (x y : Site) (e : Site × Site) : ℝ≥0∞ :=
  if h : x ∈ box N ∧ y ∈ box N ∧ e.1 ∈ box N ∧ e.2 ∈ box N then
    act (bare (Clock.graph τ N) ⟨e.1,h.2.2.1⟩ ⟨x,h.1⟩)
      (covered τ V i j ⟨x,h.1⟩ ⟨y,h.2.1⟩ ⟨e.2,h.2.2.2⟩) 1 / Z (Clock.graph τ N) 1
  else 0

theorem triple (a x y b : ↥(box N)) (v : List ↥(box N)) :
    (∑' u, ∑' w, Excursion.atom τ a x y b v u w) =
      bare (Clock.graph τ N) a x v * integrate v
        (act (bare (Clock.graph τ N) x y) (act (bare (Clock.graph τ N) y b) (Z (Clock.graph τ N)))) 1 /
        Z (Clock.graph τ N) 1 := by
  rw [integrate_act _ _ (measurable_act _ (measurable_Z _))]
  simp only [integrate_act _ _ (measurable_Z _),Excursion.atom,div_eq_mul_inv,ENNReal.tsum_mul_right]
  simp only [mul_assoc,ENNReal.tsum_mul_left]

theorem front_word (a x y b : ↥(box N)) (v : List ↥(box N))
    (hy : y.val ∈ Contact.region V j) (hne : ∃ z ∈ v, z.val - y.val ∈ box (2^i)) :
    (∑' u, ∑' w, Excursion.atom τ a x y b v u w) ≤
      bare (Clock.graph τ N) a x v * integrate v (covered τ V i j x y b) 1 / Z (Clock.graph τ N) 1 := by
  obtain ⟨z,hz,h⟩ := hne
  rw [triple,act_reverse _ x y (measurable_act _ (measurable_Z _)),
    Signed.two_legs _ x b y (measurable_Z _)]
  refine ENNReal.div_le_div_right (mul_le_mul_right (supported v zero_le_one ?_) _) _
  intro s hs _ ht
  have ht' : y ∈ tube V i j s := ⟨hy,z,h,(ht z).mpr hz⟩
  rw [covered,ite_eq_left ht',timed_vacuum _ hs]

theorem front_sum (a x y b : ↥(box N)) (hy : y.val ∈ Contact.region V j) :
    (∑' v, ∑' u, ∑' w, if ∃ z ∈ v, z.val - y.val ∈ box (2^i) then
      Excursion.atom τ a x y b v u w else 0) ≤ front τ V i j N x.val y.val (a.val,b.val) := by
  have h : x.val ∈ box N ∧ y.val ∈ box N ∧ a.val ∈ box N ∧ b.val ∈ box N :=
    ⟨x.property,y.property,a.property,b.property⟩
  rw [front,dite_eq_left h,act,div_eq_mul_inv,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun v => ?_
  by_cases hz : ∃ z ∈ v, z.val - y.val ∈ box (2^i)
  · simp only [ite_eq_left hz]
    exact front_word τ a x y b v hy hz
  simp [hz]

open Current.Twist.Row.Aperture.Chosen (ends mark)
open Prediction (observedSites)

def prior (V : Annulus) (i j N : ℕ) :=
  ∑ x ∈ Contact.region V j, ∑ y ∈ Contact.region V j, ∑ e ∈ Contact.window j, front τ V i j N x y e

private theorem stage (V : Annulus) (i j : ℕ) (x : ↥(box N)) (s : ↥(box N) → ℝ) :
    (∑ y, (tube V i j s).indicator (fun y => mark V j y *
      beat (Clock.graph τ N) (ends j) x y s) y) * Z (Clock.graph τ N) s =
      ∑ y ∈ observedSites (box N) (Contact.region V j),
        ∑ b ∈ observedSites (box N) (box (2^j)), covered τ V i j x y b s := by
  rw [← Current.Twist.Row.Aperture.Chosen.sum_weight,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Set.indicator_apply]
  by_cases hy : y ∈ tube V i j s
  · simp only [ite_eq_left hy,covered,beat,mark,ends,Current.Twist.Row.Aperture.Chosen.sum_weight,Finset.sum_mul,mul_assoc]
  simp [hy,covered]

private theorem through (V : Annulus) (i j : ℕ) (a x : ↥(box N)) :
    act (bare (Clock.graph τ N) a x) (fun s =>
      (∑ y, (tube V i j s).indicator (fun y => mark V j y *
        beat (Clock.graph τ N) (ends j) x y s) y) * Z (Clock.graph τ N) s) 1 / Z (Clock.graph τ N) 1 =
      ∑ y ∈ observedSites (box N) (Contact.region V j),
        ∑ b ∈ observedSites (box N) (box (2^j)), front τ V i j N x.val y.val (a.val,b.val) := by
  let E := observedSites (box N) (box (2^j))
  have h (y : ↥(box N)) : Measurable fun s => ∑ b ∈ E, covered τ V i j x y b s :=
    Finset.measurable_sum E fun b _ => measurable_covered τ V i j x y b
  simp only [stage τ]
  rw [Marks.act_sum _ _ (fun y _ => h y),ENNReal.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Marks.act_sum _ _ (fun b _ => measurable_covered τ V i j x y b),ENNReal.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : x.val ∈ box N ∧ y.val ∈ box N ∧ a.val ∈ box N ∧ b.val ∈ box N :=
    ⟨x.property,y.property,a.property,b.property⟩
  rw [front,dite_eq_left he]

theorem prior_eq (i : ℕ) (hN : (V.C+2)*2^j ≤ N) :
    prior τ V i j N =
      part (Clock.graph τ N) (ends j) [mark V j] (mark V j) (ends j) (tube V i j) 1 := by
  have he : 2^j ≤ N := (Nat.le_mul_of_pos_left _ (show 0 < V.C+2 by omega)).trans hN
  have hr : Contact.region V j ⊆ box N := Current.Twist.Row.Aperture.Chosen.box_in hN
  unfold prior
  simp only [Current.Twist.Row.Aperture.Chosen.site_sum hr,Current.Twist.Row.Aperture.Chosen.window_sum he]
  rw [part,Long.Cone.Order.mass,Long.Cone.Order.start,walk_cons,walk_nil]
  simp only [hop,ends,mark,Current.Twist.Row.Aperture.Chosen.sum_weight,ENNReal.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    (through τ V i j a x).symm
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay
end
