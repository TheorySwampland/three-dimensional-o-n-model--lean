module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner.Touch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Isolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Steps

/-! # Uniform exponential decay on the four-insertion inner cylinder -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Inner.Family (positions position_inside)
open Matrix
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

/-- Four independent angular insertions on an open cylinder, including
the arbitrary Gram factor used on the two ends. The stride is chosen
once for all the samples, before taking the filtered trace. -/
theorem estimate : Estimate := by
  intro H hH
  obtain ⟨S,J,hs,hJ,h⟩ := Plate.parameters H hH
  refine ⟨J,by omega,?_⟩
  intro β T d height D E q₁ q₂ R m n hm hr g a hp hcost F τ hf hc I _ _ G hG
  obtain ⟨hgp,hgT⟩ := h m R hm hr
  have hsmall := fun p lo hi => (hgp p lo hi).1
  obtain ⟨p,lo,hi,hgap⟩ := hf.isolate g hs hm hsmall
  obtain ⟨hstep,hx,hy⟩ := hgp p lo hi
  obtain ⟨hlen,hfit⟩ := Plate.stride_room hs lo hstep
  have hr₂ := (Nat.mul_le_mul_right m hJ).trans hr
  have hr₀ : 2 ≤ R := by omega
  have hT : 4*(S*m) ≤ T.val := by
    have := g.width_le
    have := g.x_margin
    omega
  have budget := Strip.Plate.budget g hm hr₂ hp hcost
  have hu {b : Fin 7 → ℤ} (hb : Inside m b) {j : ℤ}
      (hj : j.natAbs ≤ 100*m) (i : Chess.Slot) :
      2 * |positions b j i| ≤ 200*(m : ℤ) := by
    have := position_inside hb hj i
    rw [← Int.natCast_natAbs]
    omega
  let aux := fun (b : Fin 7 → ℤ) (k l j : ℤ) =>
    moved β F T d height (positions b j) ((p : ℤ)*k) (4*(p : ℤ)*l)
  refine bound_of_samples β F T d height G hG hm hc aux ?_ ?_ ?_ ?_
  · intro b hb j hj
    have hv := hfit 0 0 (by omega) (by omega)
    simp only [Nat.cast_zero,mul_zero,abs_zero,add_zero] at hv
    simpa only [aux,mul_zero] using
      east_samples hf g budget hr₂ hx (u := positions b j) (fun i => (hu hb hj i).trans hv)
  · intro b hb k _ hk j hj
    have hv := hfit k 0 hk (by omega)
    simp only [Nat.cast_zero,mul_zero,abs_zero,add_zero] at hv
    exact north_samples hf g budget hr₂ hy (u := positions b j) (v := (p:ℤ)*k) (by omega) (fun i => by have := hu hb hj i; omega)
  · intro b hb k hk hk' l hl hl'
    have hv := hfit k l hk' hl'
    let v := (p:ℤ)*k
    let w := 4*(p:ℤ)*l
    change 200*(m : ℤ) + |v| + |w| ≤ (R:ℤ) at hv
    have tv := abs_nonneg v
    have tw := abs_nonneg w
    have ht := hf.time_bound (u := positions b 0) (v := v) (w := w) (fun i => by
      have := hu hb (j := 0) (by simp) i
      omega)
    obtain ⟨hinj,hsep⟩ := hf.separated g hr₀ (positions b 0) v w (by omega) (by omega) ht
    have ht' := budget.ordinary hgT hT (F.events height (positions b 0) v w)
      (Chess.slot 0) (F.neg (Chess.slot 0).2) hinj hsep (hgap b hb k l hk hk' hl hl')
    refine Eq.mp (congrArg (Samples (100*m) (Real.exp m) _) ?_) ht'
    funext j
    dsimp only [aux,moved]
    rw [F.events_position height b _ _ j]
  · intro b j
    have hE := g.y_margin
    simpa only [aux,mul_zero,positions] using moved_zero β hf hr₀ (by omega) (positions b j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner
end
