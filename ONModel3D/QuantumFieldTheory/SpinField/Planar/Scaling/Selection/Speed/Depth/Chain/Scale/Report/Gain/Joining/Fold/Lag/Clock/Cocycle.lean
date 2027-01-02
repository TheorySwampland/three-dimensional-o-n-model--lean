module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Sample

/-! Compare the same physical position read directly or by a second visit. The first derivative of each recentered edge is invertible uniformly on the retained interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Meet Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Meet.Weight (actual threshold)
open Align (Through)
open scoped Topology Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {l : Filter ℕ} {w J : ℕ → ℝ} {v : Family ℕ X X}
    [FiniteDimensional ℝ X]


private theorem reversible (ht : Tendsto (fun s => origin (v s).derivSeries) l (𝓝 0)) :
    ∀ᶠ s in l, IsUnit (Meet.Posterior.first (Move.renewal v s)) := by
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually_lt_const one_pos]
    with s hs
  have he : Meet.Posterior.first (Move.renewal v s) = 1 - -origin (v s).derivSeries := by
    ext x
    rw [sub_neg_eq_add,Meet.Posterior.first_apply,Move.renewal,Pi.add_apply,
      FormalMultilinearSeries.add_apply,_root_.add_apply,
      FormalMultilinearSeries.id_apply_one,_root_.add_apply,origin_deriv]
    rfl
  rw [he]
  exact isUnit_one_sub_of_norm_lt_one (by rw [norm_neg]; exact hs)

local notation "arg" => fun (s i : ℕ) => Ordinary.argument R s (-(i:ℤ))

set_option maxHeartbeats 1200000

theorem cocycle (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (h₀ : ∀ s, R s 0 = 0) (hf : Recenter.Follows l w J R v)
    (ht : Tendsto (fun s => origin (v s).derivSeries) l (𝓝 0)) (C n : ℕ) :
    ∀ᶠ s in l, ∀ i : ℕ, i+C ≤ actual w J s → ∀ d ≤ C,
      Through n (((arg) (s-i) d).comp ((arg) s i)) ((arg) s (i+d)) := by
  have hN := (Residue.Depth.room_limit hw (Contact.room hw hJ.nonneg hJ.room)).2
  have hlocal := hJ.contains hw ((hf n).and (hN.eventually_ge_atTop C)) 1
  have hunit := hJ.contains hw (reversible ht) 1
  filter_upwards [hf n,hlocal,hunit] with s he hl hu i hi d hd
  rw [one_mul] at hl hu
  have h := Depth.inside ((show Nat.dist s (s-i) ≤ actual w J s by unfold Nat.dist; omega).trans_lt
    (Nat.cast_lt.mp hl))
  induction d with
  | zero =>
    rw [Nat.add_zero,Nat.cast_zero,neg_zero,Ordinary.argument,ite_eq_left rfl,
      Through.id (Ordinary.argument_zero h₀ s (-(i:ℤ)))]
    exact Through.refl _ _
  | succ d ih =>
    have h₁ := he (i+d) (by omega)
    have h₂ := (h.1 d (hd.trans h.2)).comp (Through.refl n ((arg) s i))
    rw [FormalMultilinearSeries.comp_assoc,Nat.sub_sub] at h₂
    have h₃ := (h₂.trans (ih (by omega))).trans h₁.symm
    have h₄ : IsUnit (Meet.Posterior.first (Move.renewal v (s-(i+(d+1))))) :=
      Depth.inside ((show Nat.dist s (s-(i+(d+1))) ≤ actual w J s by
        unfold Nat.dist; omega).trans_lt (Nat.cast_lt.mp hu))
    apply Align.cancel _ h₄ _ (Ordinary.argument_zero h₀ s _) h₃
    ext x
    rw [FormalMultilinearSeries.comp_coeff_zero',Ordinary.argument_zero h₀,_root_.zero_apply,
      _root_.zero_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
