module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Front

/-! Actual lattice samples for the two kinds of cost in a moving
external insertion. The error tolerance also allows approximation of
the norm of the initial exterior vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Packing (sites History price)
open Detection.Mixing (borel Priced)
open Detection.Positive.Cross (Space Frame)
open Stress.Fixed.Gap.Compact (ProductControl)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {S : Finset E}
    {ι : Type*} {l : Filter ι} {X : ι → Observable} {r : ι → ℕ}
    {C U L M a : ℝ}

def Start (l : Filter ι) (X : ι → Observable) (r : ι → ℕ)
    (S : Finset E) (M L a : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ᶠ i in l,
    ∃ (R p : ℕ) (w : Front S.card (r i) (X i)) (z : Space),
      2 ≤ R ∧ w.inside R ∧ 8*R < p ∧ ‖z‖ ≤ L+ε ∧
      Prices S M (fun j : Fin S.card => prediction (w.read j.succ) (w.radius j.succ)) ∧
      |a - ⟪borel p w.total,z⟫_ℝ| ≤ ε

def Sample (l : Filter ι) (X : ι → Observable) (r : ι → ℕ)
    (S : Finset E) (M L a : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ᶠ i in l,
    ∃ (Z : Observable) (w : Word S.card (r i) (X i) Z),
      prediction (w.read (Fin.succ 0)) (w.radius (Fin.succ 0)) ≤ L+ε ∧
      Prices S M (fun j : Fin S.card =>
        prediction (w.read j.succ.succ) (w.radius j.succ.succ)) ∧ |a-w.value| ≤ ε

private theorem close {D : ℝ}
    (h : ∀ ε > (0:ℝ), ∃ x, |a-x| ≤ ε ∧ |x| ≤ D * (L+ε)) :
    |a| ≤ D * L := by
  have ht : Tendsto (fun ε : ℝ => ε + D*(L+ε)) (𝓝[>] 0) (𝓝 (D*L)) := by
    have h₀ : ContinuousAt (fun ε : ℝ => ε + D*(L+ε)) 0 := by fun_prop
    simpa only [add_zero,zero_add] using (h₀.continuousWithinAt (s := Set.Ioi (0:ℝ))).tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨x,hx,hx'⟩ := h _ he
  have hh := abs_sub_le a x 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (add_le_add hx hx')

theorem Start.bound (h : Start l X r S M L a) (hC : WallCost C) (hc : 0 < C)
    (hu : 0 ≤ U) (hx : Priced l r X U) :
    |a| ≤ (price S * (C*M)^S.card) * (C^2*U*L) := by
  rw [← mul_assoc]
  refine close fun ε he => ?_
  obtain ⟨i,⟨R,p,w,z,hr,hi,hp,hz,hw,ha⟩,hx'⟩ := ((h ε he).and_eventually hx).exists
  exact ⟨_,ha,by rw [mul_assoc]; exact w.initial hC hc hu hx'.2.2 hw hr hi hp z hz⟩

theorem Sample.bound (h : Sample l X r S M L a)
    (hC : ProductControl (XY.freeState betaChi) C) (hc : 0 < C) (hu : 0 ≤ U)
    (hl : 0 ≤ L) (hx : Priced l r X U) :
    |a| ≤ (price S * (C*M)^S.card) * (C^2*U*L) := by
  rw [← mul_assoc]
  refine close fun ε he => ?_
  obtain ⟨i,⟨Z,w,hz,hw,ha⟩,hx'⟩ := ((h ε he).and_eventually hx).exists
  exact ⟨_,ha,by rw [mul_assoc]; exact rough hC hc hu (by positivity) w hx'.2.2 hz hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
