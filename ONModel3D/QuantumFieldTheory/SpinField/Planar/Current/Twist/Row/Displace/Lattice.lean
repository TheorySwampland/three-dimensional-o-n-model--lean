module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Local.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Short
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! The displacement bound at a regular ordinary scale. The
inner windows need no regularity assumption. Their exit cost
is absorbed at their own axial scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open Scaling.Thermal Scaling.Thermal.Length StatisticalMechanics.PhaseDiagram Critical
open NonGaussian.Bridge (response row)
open NonGaussian.Bridge.Prediction (region region_mono mem_region)
open NonGaussian.Height (point)
open NonGaussian.Height.Wave (Space)
open NonGaussian.Height.Normal (Form)
open Weak (level level_pos level_sq)
open Critical.Drop (axial)

variable {I E : Type} [Fintype I] [Fintype E]
    (g : NonGaussian.Bridge.Graph I E) (q : I → ℝ)
    (loc : I → Site) (P : Site → I) (o : Site) (c : Space)
    (C : Finset I) (β : Band)

structure Chart (s : ℕ) : Prop extends Cell loc P c C s where
  left : ∀ i ∈ C, P (loc i) = i
  within : ∀ i ∈ C, loc i ∈ region o (3*s)
  size : (s:ℝ)^3 ≤ C.card

def Comparison (Z : Finset Site) : Prop :=
  ∀ z : Site, ∀ R t : ℕ, 6*t ≤ R → region z R ⊆ Z →
    ∀ u, 0 ≤ u → u ≤ q → (∀ x ∈ region z R, u (P x) = 1) →
    ∀ x ∈ region z (3*t), ∀ y ∈ region z (3*t),
      spinTwoPoint (XY.freeState β) (y-x) ≤
        response g u (P x) (P y) + 12 * axial (XY.freeState β) R

def Collar (B : ℕ) : Prop :=
  12 ≤ B ∧ ∀ β : Band, ∀ r : ℕ, 1 ≤ r →
    24 * axial (XY.freeState β) (B*r) ≤ axial (XY.freeState β) (18*r)

theorem collar : ∃ B, Collar B := by
  obtain ⟨B,hB,h⟩ := Interior.enlargement
  refine ⟨2*B,by omega,fun β r hr => ?_⟩
  rw [show 2*B*r = B*(2*r) by ring,show 18*r = 9*(2*r) by ring]
  exact h B le_rfl _ (in_band β.property) _ (by omega)

variable {g q loc P o c C β} {α K d : ℝ} {s B L r n k : ℕ}

omit [Fintype I] in
theorem Chart.sub (hc : Chart loc P o c C s) (hL : 12 ≤ L) {x : Site}
    (hx : ‖point x - c‖ ≤ (s:ℝ)/4) : x ∈ region o (L*s) := by
  have he := hc.right x hx
  have hi := hc.within (P x) (hc.inside _ (by rwa [he]))
  rw [he] at hi
  exact region_mono _ (Nat.mul_le_mul_right _ (by omega)) hi

theorem Chart.upper (hc : Chart loc P o c C s) (hs : 1 ≤ s)
    (hh : ∀ i ∈ C, ∀ j ∈ C,
      response g q i j ≤ 2 * spinTwoPoint (XY.freeState β) (loc j-loc i))
    (i : I) (hi : i ∈ C) :
    total g q i C ≤ 72*slidingConstant*level β s^2*C.card := by
  let D := C.image loc
  have hinj : Set.InjOn loc C := fun x hx y hy he =>
    (hc.left x hx).symm.trans ((congrArg P he).trans (hc.left y hy))
  have hd : D.card = C.card := Finset.card_image_of_injOn hinj
  have h₀ : ∀ x ∈ D, x-o ∈ box (3*s) := by
    intro _ hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact mem_region.mp (hc.within _ hj)
  have h₁ (x) (hx : x ∈ D) (y) (hy : y ∈ D) :
      response g q (P x) (P y) ≤ 2 * spinTwoPoint (XY.freeState β) (y-x) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    rw [hc.left _ hu,hc.left _ hv]
    exact hh _ hu _ hv
  have hb := in_band β.property
  have he := Jump.upper g q P hb hs (hd.symm ▸ hc.size : (s:ℝ)^3 ≤ D.card)
    h₀ h₁ (loc i) (Finset.mem_image_of_mem _ hi)
  rw [hd,hc.left _ hi,Finset.sum_image hinj] at he
  rw [level_sq hb]
  exact le_trans (le_of_eq (Finset.sum_congr rfl (fun j hj => by rw [hc.left _ hj]))) he


theorem Chart.bounds (hc : Chart loc P o c C s) (hB : Collar B)
    (hs : 1 ≤ s) (hr : Room α K s k B n r) (hw : Remote.Wide β d L s)
    (hq : 0 ≤ q) (hf : ∀ x ∈ region o (L*s), q (P x) = 1)
    (hh : ∀ i ∈ C, ∀ j ∈ C,
      response g q i j ≤ 2 * spinTwoPoint (XY.freeState β) (loc j-loc i))
    (hp : Comparison g q P β (region o (L*s))) :
    Bounds g q P c C s B r (d*level β s^2) (72*slidingConstant*level β s^2) := by
  have h₀ := Nat.mul_le_mul_right s hw.size
  refine ⟨?_,?_,hc.upper hs hh,?_⟩
  · intro i hi
    simpa only [hc.left _ hi] using hf _ (region_mono o (by omega) (hc.within _ hi))
  · intro i hi j hj
    have hx := hc.within i hi
    have hy := hc.within j hj
    have he := hp o _ s (by omega) (Finset.Subset.refl _) q hq le_rfl hf _ hx _ hy
    rw [hc.left i hi,hc.left j hj] at he
    have hd := sub_mem_double_box (mem_region.mp hy) (mem_region.mp hx)
    rw [sub_sub_sub_cancel_right] at hd
    have hl := hw.lower _ (Cut.box_subset (by omega) hd)
    linarith only [he,hl,hw.drop]
  intro z u hu huv hf' x hx y hy
  have h₁ := Nat.mul_le_mul_right r hB.1
  have h₂ : region z (B*r) ⊆ region o (L*s) :=
    fun _ ha => hc.sub hw.size (hf' _ ha).1
  have he := hp z _ r (by omega) h₂ u hu huv (fun _ hl => (hf' _ hl).2)
    _ (region_mono _ (by omega) hx) _ (region_mono _ (by omega) hy)
  have hd := sub_mem_double_box (mem_region.mp hy) (mem_region.mp hx)
  rw [sub_sub_sub_cancel_right] at hd
  have ht : axial (XY.freeState β) (18*r) ≤ spinTwoPoint (XY.freeState β) (y-x) :=
    (Return.Active.band β).magnetic_order.axis_le
      ((NonGaussian.Charge.Cube.l1_le hd).trans (by omega))
  have hl : 2*d*level β s^2 ≤ axial (XY.freeState β) (18*r) := by
    apply hw.lower
    rw [mem_box_norm,Pi.norm_single,Int.norm_natCast]
    have h₃ := hr.thin
    rw [mul_assoc] at h₃
    exact Nat.cast_le.mpr (by omega)
  have h₃ := hB.2 β r (by have := hr.size; omega)
  linarith only [he,ht,hl,h₃]

variable [DecidableEq I] {A : Form}

theorem Chart.event_le (hc : Chart loc P o c C s) (hB : Collar B) (hd : 0 < d)
    (hs : 1 ≤ s) (hr : Room α K s k B n r) (hw : Remote.Wide β d L s)
    (hq : 0 ≤ q) (hf : ∀ x ∈ region o (L*s), q (P x) = 1)
    (hh : ∀ i ∈ C, ∀ j ∈ C,
      response g q i j ≤ 2 * spinTwoPoint (XY.freeState β) (loc j-loc i))
    (hp : Comparison g q P β (region o (L*s))) (hA : ‖A‖ ≤ 1)
    (a : I) :
    ENNReal.ofReal (fraction d (72*slidingConstant) n * total g q a C) ≤
      row g q a C (event (child loc K k) (good loc C A α s k)) := by
  have h₀ := sq_pos_of_pos (level_pos (in_band β.property) hs)
  have h₁ := slidingConstant_pos
  rw [← fraction_scale _ _ _ h₀]
  exact displacement hr hA hc.toCell (by positivity) (by positivity)
    (hc.bounds hB hs hr hw hq hf hh hp) hq a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
