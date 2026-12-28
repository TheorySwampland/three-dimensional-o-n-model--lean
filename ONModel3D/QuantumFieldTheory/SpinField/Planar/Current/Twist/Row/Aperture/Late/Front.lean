module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Definition

/-! Integrate the two legs after the first marked position, leaving the
prefix unintegrated until the neighborhood test has been applied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

variable {N i j : ℕ} {V : Annulus}

def covered (V : Annulus) (i j : ℕ) (x y b : ↥(box N)) : Reading ↥(box N) :=
  fun s => if y ∈ tube V i j s then
    ENNReal.ofReal (pairResponse (graph N) s x b y / 2) * Z (graph N) s else 0

theorem measurable_covered (V : Annulus) (i j : ℕ) (x y b : ↥(box N)) :
    Measurable (covered V i j x y b) :=
  Measurable.ite (tube_seen V i j y)
    (((continuous_pairResponse _ _ _ _).div_const 2).measurable.ennreal_ofReal.mul (measurable_Z _))
    measurable_const

def front (V : Annulus) (i j N : ℕ) (x y : Site) (e : Site × Site) : ℝ≥0∞ :=
  if h : x ∈ box N ∧ y ∈ box N ∧ e.1 ∈ box N ∧ e.2 ∈ box N then
    act (bare (graph N) ⟨e.1,h.2.2.1⟩ ⟨x,h.1⟩)
      (covered V i j ⟨x,h.1⟩ ⟨y,h.2.1⟩ ⟨e.2,h.2.2.2⟩) 1 / Z (graph N) 1
  else 0

private theorem integrate_act {I : Type} [DecidableEq I] [Fintype I] (v : List I)
    (B : Kernel I) {F : Reading I} (hF : Measurable F) :
    integrate v (act B F) 1 = ∑' u, B u * integrate (v++u) F 1 := by
  have hm (u : List I) : Measurable (fun s => B u * integrate u F s) :=
    (measurable_integrate _ hF).const_mul _
  unfold act
  rw [integrate_sum v hm]
  exact tsum_congr fun u => by
    rw [integrate_smul v (measurable_integrate _ hF),Signed.integrate_append]

theorem triple (a x y b : ↥(box N)) (v : List ↥(box N)) :
    (∑' u, ∑' w, Excursion.atom a x y b v u w) =
      bare (graph N) a x v * integrate v
        (act (bare (graph N) x y) (act (bare (graph N) y b) (Z (graph N)))) 1 /
        Z (graph N) 1 := by
  rw [integrate_act _ _ (measurable_act _ (measurable_Z _))]
  simp only [integrate_act _ _ (measurable_Z _),Excursion.atom,div_eq_mul_inv,ENNReal.tsum_mul_right]
  simp only [mul_assoc,ENNReal.tsum_mul_left]

theorem front_word (a x y b : ↥(box N)) (v : List ↥(box N))
    (hy : y.val ∈ Contact.region V j) (hne : ∃ z ∈ v, z.val - y.val ∈ box (2^i)) :
    (∑' u, ∑' w, Excursion.atom a x y b v u w) ≤
      bare (graph N) a x v * integrate v (covered V i j x y b) 1 / Z (graph N) 1 := by
  obtain ⟨z,hz,h⟩ := hne
  rw [triple,act_reverse _ x y (measurable_act _ (measurable_Z _)),
    Signed.two_legs _ x b y (measurable_Z _)]
  refine ENNReal.div_le_div_right (mul_le_mul_right (supported v zero_le_one ?_) _) _
  intro s hs _ ht
  have ht' : y ∈ tube V i j s := ⟨hy,z,h,(ht z).mpr hz⟩
  rw [covered,ite_eq_left ht',timed_vacuum _ hs]

theorem front_sum (a x y b : ↥(box N)) (hy : y.val ∈ Contact.region V j) :
    (∑' v, ∑' u, ∑' w, if ∃ z ∈ v, z.val - y.val ∈ box (2^i) then
      Excursion.atom a x y b v u w else 0) ≤ front V i j N x.val y.val (a.val,b.val) := by
  have h : x.val ∈ box N ∧ y.val ∈ box N ∧ a.val ∈ box N ∧ b.val ∈ box N :=
    ⟨x.property,y.property,a.property,b.property⟩
  rw [front,dite_eq_left h,act,div_eq_mul_inv,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun v => ?_
  by_cases hz : ∃ z ∈ v, z.val - y.val ∈ box (2^i)
  · simp only [ite_eq_left hz]
    exact front_word a x y b v hy hz
  simp [hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
