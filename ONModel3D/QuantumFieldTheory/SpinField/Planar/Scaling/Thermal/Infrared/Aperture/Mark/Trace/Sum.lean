module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Sum.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Small

/-! Sum the shell estimates with the initial strip, uniformly in its final width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter Scaling.Record
open Contact (Annulus)
open scoped Topology

private theorem dyadic_power (n : ℕ) (κ : ℝ) :
    ((2 : ℝ)^n)^(-κ) = ((2 : ℝ)^(-κ))^n := by
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]

theorem narrow {V : Annulus} (h : Rates V) : Narrow V := by
  obtain ⟨d,t₀,κ,C,hκ,hC,h⟩ := h
  let q : ℝ := 2^(-κ)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hκ)
  let D := C / (1-q)
  have hD : 0 < D := div_pos hC (sub_pos.mpr hq')
  have hstep : C + D*q = D := by
    have he : D * (1-q) = C := div_mul_cancel₀ C (sub_pos.mpr hq').ne'
    linarith
  have hlim : Tendsto (fun k : ℕ => D * q^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul D
  refine ⟨d+1,?_⟩
  intro ε hε
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
  refine ⟨max t₀ k₀,?_⟩
  intro k hk i hi τ hτ
  obtain ⟨ht,hk'⟩ := max_le_iff.mp hk
  filter_upwards [h τ (i+k) (by omega) hτ] with N hN
  obtain ⟨hbase,hshell⟩ := hN
  let v := i+k
  have bound (s : ℕ) (hs : d+1 ≤ s) (t : ℕ) (hst : s+t = v) (ht' : t₀ ≤ t) :
      exposure τ v (strip (N := N) V v s) ≤ ENNReal.ofReal (D * q^t) * capital τ v := by
    induction s, hs using Nat.le_induction generalizing t with
    | base =>
      rw [dyadic_power] at hbase
      have hCD : C ≤ D := by
        calc
          C ≤ C + D*q := le_add_of_nonneg_right (by positivity)
          _ = D := hstep
      apply hbase.trans
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul hCD (pow_le_pow_of_le_one hq.le hq'.le (show t ≤ i+k by omega))
          (by positivity) hD.le)) _
    | succ s hs ih =>
      have he := hshell (s-d) (t+d+1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega),dyadic_power] at he
      have hcost : C * q^(t+d+1) ≤ C * q^t :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq'.le (by omega)) hC.le
      have prev := ih (t+1) (by omega) (by omega)
      have shell_bound := he.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcost) _)
      refine (exposure_cover τ V v s N).trans ((add_le_add shell_bound prev).trans ?_)
      rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),pow_succ',
        ← mul_assoc,← add_mul,hstep]
  exact (bound i hi k rfl ht).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hk₀ k hk')) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
