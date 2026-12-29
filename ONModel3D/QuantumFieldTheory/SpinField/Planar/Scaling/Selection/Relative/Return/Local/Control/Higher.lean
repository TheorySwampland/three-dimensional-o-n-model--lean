module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Higher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size

/-! Moment bounds for the positive-order part of the moving test operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control

open Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit MvPowerSeries Finset
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

private theorem sum_bound {I : Type*} (J : Finset I)
    (f : I → Module.Dual ℝ (regular hk))
    (hf : ∀ i ∈ J, Bound (fun x => ‖f i x‖)) :
    Bound (fun x => ‖(∑ i ∈ J, f i) x‖) :=
  (Bound.sum hf).mono fun x => by rw [LinearMap.sum_apply]; exact norm_sum_le _ _

private theorem smul_bound (c : ℝ) {f : Module.Dual ℝ (regular hk)}
    (hf : Bound (fun x => ‖f x‖)) :
    Bound (fun x => ‖(c • f) x‖) :=
  (hf.smul (norm_nonneg c)).mono fun x => by rw [LinearMap.smul_apply, norm_smul]

private theorem sub_bound {f g : Module.Dual ℝ (regular hk)}
    (hf : Bound (fun x => ‖f x‖)) (hg : Bound (fun x => ‖g x‖)) :
    Bound (fun x => ‖(f - g) x‖) :=
  (hf.add hg).mono fun x => by rw [LinearMap.sub_apply]; exact norm_sub_le _ _

private theorem transpose_bound {T : Module.End ℝ (regular hk)}
    (hT : ∀ k p, 2 ≤ p → Bound (fun x : regular hk => Moment.size hk k p (T x).val))
    {f : Module.Dual ℝ (regular hk)} (hf : Bound (fun x => ‖f x‖)) :
    Bound (fun x => ‖(Module.Dual.transpose T f) x‖) := by
  obtain ⟨k,p,hp,C,hC,hf⟩ := hf
  exact ((hT k p hp).smul hC).mono fun x => hf (T x)

/-- The coefficient at degree `d.degree` is controlled by lower-degree input coefficients
and moment bounds on the operator coefficients. -/
theorem higher_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    {Q : Series ι (Module.Dual ℝ (regular hk))}
    (hz : ∀ i, constantCoeff (F i) = 0) (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hT : ∀ d k p, 2 ≤ p → Bound (fun x : regular hk => Moment.size hk k p (T d x).val))
    (d : ι →₀ ℕ)
    (ih : ∀ c : ι →₀ ℕ, c.degree < d.degree → Bound (fun x => ‖term c Q x‖)) :
    Bound (fun x => ‖term d (Center.higher F (fun j => Module.Dual.transpose (T j)) Q) x‖) := by
  let R : Series ι (Module.Dual ℝ (regular hk)) :=
    ofFn fun c => if c.degree < d.degree then term c Q else 0
  have hsame : Center.Same d.degree Q R := by
    intro c hc
    simp only [R, term_ofFn, ite_eq_left hc]
  rw [Center.higher_gain hz hd (fun j => Module.Dual.transpose (T j)) hsame d
    (Nat.lt_succ_self _)]
  have hR (c : ι →₀ ℕ) : Bound (fun x => ‖term c R x‖) := by
    by_cases hc : c.degree < d.degree
    · simpa only [R, term_ofFn, ite_eq_left hc] using ih c hc
    · exact ⟨0,2,le_rfl,0,le_rfl,fun x => by simp [R,hc]⟩
  have hchange (c : ι →₀ ℕ) : Bound (fun x => ‖term c (change (Letter.step F) R) x‖) := by
    simp only [Series.change, AddMonoidHom.coe_mk, ZeroHom.coe_mk, term_ofFn]
    exact sum_bound _ _ fun e _ => smul_bound _ (hR e)
  change Bound (fun x => ‖term d
    (lift (fun j => Module.Dual.transpose (T j)) (change (Letter.step F) R) -
      linear (Module.Dual.transpose (T 0)) R) x‖)
  rw [map_sub, lift_term, term_linear]
  apply sub_bound
  · apply sum_bound
    intro e _
    exact transpose_bound (hT e.1) (hchange e.2)
  · exact transpose_bound (hT 0) (hR d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control
end
