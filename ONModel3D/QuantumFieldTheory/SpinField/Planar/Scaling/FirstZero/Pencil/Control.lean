module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Trace

/-! The two removal bounds pass to a coefficientwise limit. In the
second direction the limiting coefficient of the linear term gives
the exact bound, even when the limiting pencil is degenerate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {μ : FieldLaw 2} {A : Source} {f : ι → RealTest}
  {c : Data} {C B : ℝ}

theorem Tracks.price (ht : Tracks L μ A f c) :
    Tendsto (fun i => Pencil.price μ (f i) (A 1)) L (𝓝 ‖c 0 1‖) := by
  simpa [norm_coeff,word,Pencil.price] using (ht 0 1).norm

theorem Tracks.control [L.NeBot] (ht : Tracks L μ A f c) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ᶠ i in L, Window (f i)) {C : ℝ} (ha' : Pencil.price μ (A 0) (A 1) ≤ C)
    (hf' : ∀ᶠ i in L, Pencil.price μ (f i) (A 1) ≤ C) : Control c C ‖c 0 1‖ := by
  have hr (j k) : c j k = (‖c j k‖ : ℂ) :=
    tendsto_nhds_unique_of_eventuallyEq (ht j k) (ht j k).norm.ofReal
      (hf.mono fun _ hi => coeff_eq_norm hm ha hi j k)
  refine ⟨?_,(norm_nonneg _).trans ha',?_,hr 0 1,hr,?_,?_⟩
  · intro j k
    refine le_of_tendsto (ht j k).norm ?_
    filter_upwards [hf,hf'] with i hi hi'
    exact coeff_bound hm ha hi ha' hi' j k
  · refine tendsto_nhds_unique_of_eventuallyEq (ht 0 0) tendsto_const_nhds ?_
    filter_upwards with i
    simp [coeff,word,moment]
  · intro j k
    refine le_of_tendsto_of_tendsto ((ht (j+1) k).norm.const_mul _) ((ht j k).norm.const_mul C) ?_
    filter_upwards [hf] with i hi
    exact (coeff_left hm ha hi j k).trans (mul_le_mul_of_nonneg_right ha' (norm_nonneg _))
  · intro j k
    refine le_of_tendsto_of_tendsto ((ht j (k+1)).norm.const_mul _) (ht.price.mul (ht j k).norm) ?_
    filter_upwards [hf] with i hi
    exact coeff_right hm ha hi j k

theorem Control.thin (h : Control c C B) (hz : c 0 2 = 0) : Thin c :=
  thin_of_second h.left (h.right 0) hz

theorem Control.trace_pos (h : Control c C B) {w : ℂ} (hne : row c 1 w ≠ 0) : 0 < B := by
  by_contra! hB
  apply hne
  have hz (j : ℕ) : c j 1 = 0 := by
    have hj := (h.right j 0).trans (mul_nonpos_of_nonpos_of_nonneg hB (norm_nonneg _))
    simpa using hj
  simp only [row,hz,zero_mul,tsum_zero]

theorem Control.at_trace (h : Control c C B) (hp : 0 < B) (hz : value c (0,-(B:ℂ)⁻¹) = 0) :
    Thin c :=
  thin_of_trace h.bound h.nonneg hp h.vacuum h.trace (h.real 0) h.left (h.right 0) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
