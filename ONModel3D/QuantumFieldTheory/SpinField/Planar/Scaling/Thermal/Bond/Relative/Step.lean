module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Axis

/-! Joint extraction of the magnetic and heat doubling steps. The
numerical crossing margin then applies to their quotient at every
sufficiently large radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {v : ℕ → ℕ} {hS : IsRawField S} {f : RealTest}

/-- The limit of the normalization and the two rates is obtained on
one subsequence. Independent choices of magnetic and thermal cluster
points would not suffice here. -/
theorem Recovers.doublings (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hv : Tendsto v atTop atTop) :
    ∃ (k : ℕ → ℕ) (Q : FieldLaw 2) (Δ e c : ℝ), StrictMono k ∧
      Q ∈ clusterLaws ν S f ∧ Detected Q Δ e ∧ 2*Δ ≤ e ∧
      e + 1/1000 < min (4*Δ) (11/4) ∧ 0 < c ∧
      Tendsto (fun i => axial ν (v (k i)) / b ν S f (v (k i)) ^ 2) atTop (𝓝 c) ∧
      Tendsto (fun i => axial ν (2 * v (k i)) / axial ν (v (k i))) atTop (𝓝 (2 ^ (-2*Δ))) ∧
      Tendsto (fun i => Unit.p ν (2 * v (k i)) / Unit.p ν (v (k i))) atTop (𝓝 (2 ^ (-e))) := by
  obtain ⟨w,hw',hw⟩ := strictMono_subseq_of_tendsto_atTop hv
  have hs : StrictMono (fun n : ℕ => n + 1) := strictMono_id.add_const 1
  have hp (i : ℕ) : 0 < v (w (i+1)) := Nat.zero_lt_of_lt (hw (Nat.succ_pos i))
  obtain ⟨l,Q,hl,hc,_⟩ := probe_extract hν hS hf (vanishing_reciprocal (hw.comp hs) hp)
  let k (i : ℕ) := w (l i+1)
  have hk : StrictMono k := (hw'.comp hs).comp hl
  have hu : StrictMono (v ∘ k) := (hw.comp hs).comp hl
  have hp' (i : ℕ) : 0 < v (k i) := hp (l i)
  obtain ⟨Δ,e,hd,_,_,hu',hm,ht,_⟩ := h.joint hν hf hu (hup := hp') hc
  have hQ : Q ∈ clusterLaws ν S f := ⟨_, vanishing_reciprocal hu hp', hc.1⟩
  have h₂ : Tendsto (fun i => ((2 * v (k i) : ℕ) : ℝ) / v (k i)) atTop (𝓝 2) := by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [Nat.cast_mul, Nat.cast_two, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hp' i)).ne']
  have hg := hd.axial_ratio hν hS hf hu (hup := hp') hc.1 zero_lt_two h₂
  have hd₀ := hd
  obtain ⟨_,_,⟨d⟩,_⟩ := hd
  have hunit := d.calibration hν hS hf hu (hup := hp') hc.1
  have hd' : 0 < d.unit.val := d.unit.property
  refine ⟨k,Q,Δ,e,2 * (1 / d.unit.val ^ 2),hk,hQ,hd₀,hu',hm,by positivity,hunit,hg,?_⟩
  exact ht.moving hν hu.tendsto_atTop zero_lt_two h₂

/-- Four magnetic legs, with a common improvement at each late doubling. -/
theorem Recovers.four_step (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∀ᶠ n in atTop, 2 ^ (1/1000 : ℝ) * (axial ν (2*n) / axial ν n)^2 <
      Unit.p ν (2*n) / Unit.p ν n := by
  by_contra hn
  obtain ⟨v,hv,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨k,Q,Δ,e,_,_,_,_,_,hm,_,_,hg,ht⟩ := h.doublings hν hf hv
  have hh : (2 : ℝ) ^ (1/1000 : ℝ) * (2 ^ (-2*Δ))^2 < 2 ^ (-e) := by
    rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add zero_lt_two]
    apply Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    push_cast
    linarith only [(lt_min_iff.mp hm).1]
  obtain ⟨i,hi⟩ := (Tendsto.eventually_lt ((hg.pow 2).const_mul _) ht hh).exists
  exact hbad (k i) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
