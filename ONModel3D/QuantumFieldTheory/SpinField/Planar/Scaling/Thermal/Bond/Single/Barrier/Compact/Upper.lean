module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Strong

/-! Uniformly square-integrable changes of the local signal preserve
the norm estimate. This step uses an ultrafilter for all truncations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
    {l : Filter ℕ} {X : ℕ → Bond.Observable} {w : Magnetic Q} {r B d : ℝ}

variable {p : Ultrafilter ℕ}

theorem upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (ht : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hk : (p : Filter ℕ) ≤ atTop) (hX : Approximation ν u p X)
    (hw : Weak hS f hu p (fun i => vector ν (X i)) w)
    (hr : 1/8 < r) (hr' : r < 1/4) (hB : 0 ≤ B) (hc : Tested w r B) (hd : 0 < d) :
    ∀ᶠ i in p, ‖predicted ν (width 1 (u i)) (X i)‖ ≤ B + d := by
  let e := d/3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨c,hc',G,hg⟩ := hX e he
  obtain ⟨v,_,hv⟩ := weak (x := fun i => vector ν (G i)) hS hl hk zero_le_one
    (hg.mono fun _ hi => vector_unit hi.1)
  have hs := tested hl hk hw hv hc' (hg.mono fun _ hi => hi.2.2) hc
  have ht' := bound hν hS hf ht hl hk (hg.mono fun _ hi => hi.1) hv hs.cost
    (hg.mono fun _ hi => hi.2.1) hr hr' (sq_pos_of_pos (div_pos he hc'))
  filter_upwards [hg,ht'] with i hi hj
  let R := width 1 (u i)
  have h₁ : ‖predicted ν R (X i) - predicted ν R (c • G i)‖ ≤ e := by
    refine (predict_contraction hν R _ _).trans ?_
    rw [vector_smul]
    exact hi.2.2
  have h₂ : ‖predicted ν R (G i)‖ ≤ (B+e)/c + e/c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← real_inner_self_eq_norm_sq,inner_predicted hν]
    have hh : 0 ≤ (B+e)/c * (e/c) := by positivity
    exact hj.trans (by linarith only [hh])
  refine (norm_le_norm_sub_add _ (predicted ν R (c • G i))).trans ?_
  refine (add_le_add h₁ (show ‖predicted ν R (c • G i)‖ ≤ B+e+e from ?_)).trans_eq ?_
  · rw [predicted_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc']
    exact (mul_le_mul_of_nonneg_left h₂ hc'.le).trans_eq
      (by rw [mul_add,mul_div_cancel₀ _ hc'.ne',mul_div_cancel₀ _ hc'.ne'])
  unfold e
  ring

theorem prediction {Δ : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hk : (p : Filter ℕ) ≤ atTop) (hs : Scales Q Δ) (hX : Approximation ν u p X)
    (hw : Weak hS f hu p (fun i => vector ν (X i)) w) :
    StrongOn hS f hu p (fun i => predicted ν (width 1 (u i)) (X i)) (Outer.predict (1/4) w) := by
  refine close hl hk hν hw fun δ hδ => ?_
  obtain ⟨r,hr,hr',hc⟩ := near hs (lt_add_of_pos_right ‖Outer.predict (1/4) w‖ (half_pos hδ))
  have hb := add_nonneg (norm_nonneg (Outer.predict (1/4) w)) (half_pos hδ).le
  simpa only [add_assoc,add_halves] using
    upper hν hS hf ht hl hk hX hw hr hr' hb hc (half_pos hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact
end
