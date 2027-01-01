module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Far.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Place the shell observation beside a packed graph. The latter has clearance one, so remote data determine all outer readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far

open MeasureTheory Network Network.Flow Filter
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Grid (edge band)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ} {m : ℕ} {a b : Spacing}
    {D : Finset Site}



namespace Halo

variable (H : Halo F u b m) (hb : b.val ≤ 1)
    (hu : u < 1/2) (ha : a.val ≤ 1)
    (hp : ∃ p : ℤ, b.val = F.period^p) (hr : ∃ p : ℤ, a.val = F.period^p)

def aperture (a : Spacing) : Spacing := ⟨H.zoom.val*a.val,mul_pos H.zoom.property a.property⟩

include H hp in
theorem period : ∃ p : ℤ, H.zoom.val = F.period^p := by
  obtain ⟨j,hj⟩ := H.lattice
  obtain ⟨k,hk⟩ := hp
  exact ⟨j+k,(congrArg₂ (· * ·) hj hk).trans (zpow_add₀ F.period_pos.ne' _ _).symm⟩

include hb ha hu in
theorem upper : (H.aperture a).val*u ≤ H.inner.val := by
  exact le_trans (mul_le_of_le_one_right (H.aperture a).property.le (by linarith))
    ((mul_le_of_le_one_right H.zoom.property.le ha).trans
      (mul_le_of_le_one_right H.inner.property.le hb))

include hb ha hu in
theorem fits (x : zone F m) :
    ‖H.zoom.val • x.val‖ + (H.aperture a).val*u ≤ u := by
  rw [norm_smul_of_nonneg H.zoom.property.le]
  have he : H.zoom.val * ‖x.val‖ ≤ H.inner.val * (edge m * F.ratio.val) :=
    mul_le_mul (mul_le_of_le_one_right H.inner.property.le hb) (bounds x).2.le
      (norm_nonneg _) H.inner.property.le
  apply le_trans _ H.inside.le
  rw [mul_add]
  exact add_le_add he ((H.upper hb hu ha).trans
    (le_mul_of_one_le_right H.inner.property.le (by norm_num)))

include hb ha hu in
theorem apart (x : zone F m) :
    H.inner.val + (H.aperture a).val*u ≤ ‖H.zoom.val • x.val‖ := by
  linarith only [H.upper hb hu ha,H.separated x]

def layout (hb : b.val ≤ 1) (hu : u < 1/2) (ha : a.val ≤ 1)
    (hp : ∃ p : ℤ, b.val = F.period^p) (hr : ∃ p : ℤ, a.val = F.period^p)
    (x : zone F m) : Layout F u u (1+1) where
  center := Fin.cons (H.zoom.val • x.val) (fun _ => 0)
  scale := Fin.cons (H.aperture a) (fun _ => H.inner)
  small := Fin.cases ((mul_le_of_le_one_right H.zoom.property.le ha).trans
    ((mul_le_of_le_one_right H.inner.property.le hb).trans H.small)) (fun _ => H.small)
  period := Fin.cases (by
    obtain ⟨j,hj⟩ := H.period hp
    obtain ⟨k,hk⟩ := hr
    exact ⟨j+k,(congrArg₂ (· * ·) hj hk).trans (zpow_add₀ F.period_pos.ne' _ _).symm⟩)
    (fun _ => H.lattice)
  inside := Fin.cases (H.fits hb hu ha x) (fun _ => by
    rw [Fin.cons_succ,Fin.cons_succ,norm_zero,zero_add]
    exact (mul_le_of_le_one_right H.inner.property.le (hu.le.trans (by norm_num))).trans H.inner_lt.le)
  apart i j hij := by
    have hs : H.inner.val*u + (H.aperture a).val*u ≤ ‖H.zoom.val • x.val‖ :=
      (add_le_add (mul_le_of_le_one_right H.inner.property.le (show u ≤ 1 from hu.le.trans (by norm_num))) le_rfl).trans
        (H.apart hb hu ha x)
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rw [Fin.cons_zero,Fin.cons_succ,Fin.cons_zero,Fin.cons_succ,sub_zero,add_comm]
      exact hs
    · rw [Fin.cons_zero,Fin.cons_succ,Fin.cons_zero,Fin.cons_succ,zero_sub,norm_neg]
      exact hs
    · exact (hij (congrArg Fin.succ (Subsingleton.elim _ _))).elim

theorem opened (x : zone F m) : Full.Open (H.layout hb hu ha hp hr x) (Fin.succ 0) := by
  constructor
  · simp only [layout,Fin.cons_succ,norm_zero,zero_add]
    exact H.inner_lt
  intro j hj
  cases j using Fin.cases with
  | zero =>
    simp only [layout,Fin.cons_succ,Fin.cons_zero,zero_sub,norm_neg]
    exact H.apart hb hu ha x
  | succ j => exact (hj (congrArg Fin.succ (Subsingleton.elim _ _))).elim

end Halo

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far
end
