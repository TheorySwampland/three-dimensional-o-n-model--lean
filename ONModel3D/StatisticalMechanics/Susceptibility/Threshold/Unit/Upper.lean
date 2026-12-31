module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Compress
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Collar

/-! An upper bound at a physical radius from a reader on any sufficiently
close smaller sphere. Above the reference radius one can reuse the
reference approximation, by exact nesting of the two Gibbs updates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Bond (Magnetic Observable width ball_mono)
open Bond.Single
open Bond.Single.Barrier.Compact (Weak vector_smul vector_unit predicted_smul weak nested)
open Bond.Single.History.Moment (DX)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open Read (back space)
open Read.Sharp (index radius_le)
open Read.Word.Variable (Origin Reader)
open Read.Word.Variable.Sharp (signal signal_eq antitone)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {p : Ultrafilter ℕ}
    {Δ ρ M d : ℝ} {s t b : Spacing} {v w : Magnetic Q}

private theorem index_mono (hb : b.val ≤ t.val) (n : ℕ) : index b n ≤ index t n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))

private theorem signal_prediction (ν : Bond.State) (hb : b.val ≤ t.val)
    (n : ℕ) (F : Observable) :
    ‖predicted ν (width 1 (index t n)) (signal ν b n F)‖ =
      DX ν F (width 1 (index t n)) / DX ν F (width 1 n) := by
  have ht : (index b n:ℝ)/16 ≤ width 1 (index t n) := by
    unfold width
    linarith only [Nat.cast_nonneg (α := ℝ) (index b n),Nat.cast_le (α := ℝ) |>.mpr (index_mono hb n)]
  have hn : 0 ≤ DX ν F (width 1 n) := norm_nonneg _
  rw [signal_eq,predicted_smul,nested ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn)]
  exact (div_eq_inv_mul _ _).symm

theorem upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (ha : Compact.Input ν p u r X ρ M)
    (hs : 3*t.val/4 < s.val) (hs' : s.val < t.val)
    {sc : Scales Q Δ} {x : space Q Δ} (hx : Reader ν hS f h.pos p sc s X x)
    (hd : 0 < d) :
    ∀ᶠ i in p, DX ν (X i) (width t.val (u i)) / DX ν (X i) (width 1 (u i)) ≤ ‖x‖ + d := by
  obtain ⟨w,hw,_,hx'⟩ := hx
  rw [hx']
  let e := d/3
  let B := ‖back sc s w‖
  let b : Spacing := ⟨min t.val 1,lt_min t.property one_pos⟩
  have hb : b.val ≤ t.val := min_le_left _ _
  have hb' : b.val/2 ≤ s.val := by linarith only [hb,hs,show 0 < t.val from t.property]
  have he : 0 < e := by unfold e; positivity
  obtain ⟨c,hc,G,hg⟩ := ha.approximate (t := b) (min_le_right _ _) e he
  obtain ⟨v,_,hv⟩ := weak (x := fun i => vector ν (G i)) hS h.limit.1 hk zero_le_one
    (hg.mono fun _ hi => vector_unit hi.1)
  have hC := collar_norm hν hS h hk sc hw hb' hv (hg.mono fun _ hi => hi.2.2) hc he.le
  have hi : ∀ᶠ i in p, DependsOn (G i) (Barrier.inner (index t (u i)) : Set Site) := by
    filter_upwards [hg] with i hi
    refine DependsOn.mono (Finset.coe_subset.mpr ?_) hi.2.1
    exact ball_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr (index_mono hb _)) (by norm_num))
  have ht := compress hν hS hf h.strict.tendsto_atTop h.limit.1 hk hs hs'
    (hg.mono fun _ hi => hi.1) hv hi (sq_pos_of_pos (div_pos he hc))
  filter_upwards [hg,ht] with i hi hj
  let R := width 1 (index t (u i))
  have h₁ : ‖predicted ν R (signal ν b (u i) (X i)) - predicted ν R (c • G i)‖ ≤ e := by
    refine (predict_contraction hν R _ _).trans ?_
    rw [vector_smul]
    exact hi.2.2
  have h₂ : ‖predicted ν R (G i)‖ ≤ (B+e)/c + e/c := by
    apply le_of_sq_le_sq _ (by unfold B; positivity)
    rw [← real_inner_self_eq_norm_sq,inner_predicted hν]
    have hh : 0 ≤ (B+e)/c * (e/c) := by unfold B; positivity
    have hsq : ‖Collar.project s.val v‖^2 ≤ ((B+e)/c)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hC _
    exact hj.trans (by linarith only [hh,hsq])
  refine (div_le_div_of_nonneg_right (antitone hν (X i) (radius_le t _))
    (show 0 ≤ DX ν (X i) (width 1 (u i)) from norm_nonneg _)).trans ?_
  rw [← signal_prediction ν hb]
  refine (norm_le_norm_sub_add _ (predicted ν R (c • G i))).trans ?_
  refine (add_le_add h₁ (show ‖predicted ν R (c • G i)‖ ≤ B+e+e from ?_)).trans_eq ?_
  · rw [predicted_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left h₂ hc.le).trans_eq
      (by rw [mul_add,mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne'])
  unfold B e
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
