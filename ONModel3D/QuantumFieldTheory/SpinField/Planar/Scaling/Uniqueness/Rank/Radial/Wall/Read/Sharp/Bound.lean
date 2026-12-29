module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Scaled.Bound

/-! The radial norm at half radius bounds the actual smaller heat norm,
with the same normalization. Rounding the lattice radius only increases
the conditional norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp

open Critical Critical.Interaction MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Thermal.Bond (Magnetic Vector Observable D D_pos D_antitone width direction)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (StrongOn Weak Retained Approximation)
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u m : ℕ → ℕ} {Δ ρ K d : ℝ}
    {p : Ultrafilter ℕ} {s t : Spacing} {n : ℕ} {X : ℕ → Observable}
    {v w : Magnetic Q} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open Barrier.Compact (vector_smul predicted_smul weak vector_unit)

theorem upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p (half t) w)
    (hX : Approximation ν (fun i => index t (u i)) p (fun i => signal ν t (u i)))
    (hd : 0 < d) :
    ∀ᶠ i in p, ratio ν t (u i) ≤ ‖back sc (half t) w‖ + d := by
  let e := d/3
  let B := ‖back sc (half t) w‖
  have he : 0 < e := by unfold e; positivity
  obtain ⟨c,hc,G,hg⟩ := hX e he
  obtain ⟨v,_,hv⟩ := weak (x := fun i => vector ν (G i)) hS h.limit.1 hk zero_le_one
    (hg.mono fun _ hi => vector_unit hi.1)
  have hs := collar_norm hν hS h hk sc hw hv (hg.mono fun _ hi => hi.2.2) hc he.le
  have ht := Barrier.Compact.Scaled.bound hν hS hf h.strict.tendsto_atTop h.limit.1 hk t
    (hg.mono fun _ hi => hi.1) hv (hg.mono fun _ hi => hi.2.1) (sq_pos_of_pos (div_pos he hc))
  filter_upwards [hg,ht] with i hi hj
  let R := width 1 (index t (u i))
  have h₁ : ‖predicted ν R (signal ν t (u i)) - predicted ν R (c • G i)‖ ≤ e := by
    refine (predict_contraction hν R _ _).trans ?_
    rw [vector_smul]
    exact hi.2.2
  have h₂ : ‖predicted ν R (G i)‖ ≤ (B+e)/c + e/c := by
    apply le_of_sq_le_sq _ (by unfold B; positivity)
    rw [← real_inner_self_eq_norm_sq,inner_predicted hν]
    have hh : 0 ≤ (B+e)/c * (e/c) := by unfold B; positivity
    have hsq : ‖Collar.project (ringScale t) v‖^2 ≤ ((B+e)/c)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hs _
    unfold ringScale at hsq
    exact hj.trans (by linarith only [hh,hsq])
  rw [← prediction hν t (u i)]
  refine (norm_le_norm_sub_add _ (predicted ν R (c • G i))).trans ?_
  refine (add_le_add h₁ (show ‖predicted ν R (c • G i)‖ ≤ B+e+e from ?_)).trans_eq ?_
  · rw [predicted_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left h₂ hc.le).trans_eq
      (by rw [mul_add,mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne'])
  unfold B e
  ring

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K)
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i)) (ht : t.val ≤ 1)
    {sc : Scales Q Δ} {x : space Q Δ} (hx : Reader ν hS f h.pos p sc (half t) x)
    (hd : 0 < d) :
    ∀ᶠ i in p, D ν (width t.val (u i)) / D ν (width 1 (u i)) ≤ ‖x‖ + d := by
  obtain ⟨w,hw,_,hx'⟩ := hx
  rw [hx']
  have ha := approximate hν hρ hr hK ht (h.strict.tendsto_atTop.mono_left hk) hm
  filter_upwards [upper hν hS hf h hk sc hw ha hd] with i hi
  exact (div_le_div_of_nonneg_right (D_antitone hν (radius_le t _)) (D_pos hν _).le).trans hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp
end
