module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Transfer

/-! The simultaneous exterior comparison costs one constant per root. Each root contains at least one tested shell, so the reserve for that root pays for this constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Stress.Fixed Stress.Fixed.Construction
open Shell (mirror mirror_nonneg)
open Construction.Reverse (Test)
open Real (exp)

variable {ν : ProbabilityMeasure Ω} {P : FieldLaw 2}
    {T C B γ c D H α₀ η : ℝ} {a : Strip T} {p j k l m : ℕ} {X Y : Observable}
variable {A K : ℝ} {n : ℕ}
open Stress.Fixed.Gap.Compact (ProductControl)
variable {l₀ : ℝ}

theorem Joint.product {a : Fin m → Strip T} {value : ℝ} (w : Joint ν P a value)
    (h : Reserve T D η A B C K c γ p n H α₀) (hA : 1 ≤ A)
    (hk : 0 ≤ l₀) (hle : l₀ ≤ A) (hp : ProductControl ν l₀)
    (hc : ∀ i, ∀ᶠ k in atTop,
      prediction (history ((w.view i).probe k) ((a i).count-1))
        ((w.view i).scale k ((a i).count-1)) ≤ α₀^((a i).count-1+1)) :
    value ≤ T ^ (-(D * ((∑ i,(a i).count : ℕ) : ℝ))) := by
  let y (i : Fin m) := (a i).count-1
  have hy (i : Fin m) : y i < (a i).count := Nat.sub_lt (a i).positive one_pos
  have hs : ∀ᶠ k in atTop, ∀ i, Test ((w.view i).scale k (y i))
      (history ((w.view i).probe k) (y i)) :=
    eventually_all.mpr fun i => (w.view i).whole h.scale (hy i)
  have hd : ∀ᶠ k in atTop, ∀ i, 2 ≤ (w.view i).scale k (y i) :=
    eventually_all.mpr fun i => ((w.view i).large _ (hy i)).eventually_ge_atTop 2
  refine le_of_tendsto w.limit ?_
  filter_upwards [w.apart,hs,hd,eventually_all.mpr hc] with k hx hf hn hw
  have hh := hp hn hx (fun i => (hf i).bounded) (fun i => (hf i).support)
  refine (le_abs_self _).trans (hh.trans ?_)
  have hT : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) h.scale
  rw [← neg_mul,Real.rpow_mul_natCast hT.le,← Finset.prod_pow_eq_pow_sum]
  rw [show l₀^m = ∏ _i : Fin m, l₀ by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hk (prediction_nonneg ..))
  intro i _
  have hi := hw i
  rw [Nat.sub_add_cancel (a i).positive] at hi
  exact (mul_le_mul hle hi (prediction_nonneg ..) (zero_le_one.trans hA)).trans
    (h.charge hA (a i).positive)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
