module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Segment

/-! The pencil at the end of a positive segment bounds all the
intermediate coefficients. A coefficient limit at the starting point
persists for a varying mark as the perturbation goes to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Pencil Filter
open scoped Topology

variable {μ : FieldLaw 2} {A B : Source}

theorem segment_rows {ι : Type*} {L : Filter ι} [L.NeBot] {t : ι → ℝ}
    {f : ι → RealTest} {c : Data} {C : ℝ}
    (hm : RegularLaw μ) (ha : Valid A) (hb : Valid B) (hf : ∀ i, Window (f i))
    (hC : 0 ≤ C) (hbound : ∀ i, Bound (coeff μ (A+B) (f i)) C)
    (hc : Tracks L μ A f c) (ht : Tendsto t L (𝓝[>] 0)) (k : ℕ) :
    TendstoLocallyUniformly (fun i => row (coeff μ (A + t i • B) (f i)) k) (row c k) L ∧
      TendstoLocallyUniformly (fun i => row (coeff μ A (f i)) k) (row c k) L ∧
      Continuous (row c k) := by
  have ht₀ : Tendsto t L (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ i in L, 0 < t i := ht.eventually self_mem_nhdsWithin
  have hs := hpos.and (ht₀.eventually_le_const zero_lt_one)
  have hbase (i : ι) : Bound (coeff μ A (f i)) C := by
    intro j l
    simpa only [zero_smul,add_zero] using
      (coeff_mono hm ha hb (hf i) le_rfl zero_le_one j l).trans (hbound i j l)
  have hmove : ∀ᶠ i in L, Bound (coeff μ (A + t i • B) (f i)) C :=
    hs.mono fun i h j l =>
      (coeff_mono hm ha hb (hf i) h.1.le h.2 j l).trans (hbound i j l)
  have he (j l : ℕ) : Tendsto (fun i => coeff μ (A + t i • B) (f i) j l) L (𝓝 (c j l)) := by
    have hd : Tendsto (fun i => coeff μ (A + t i • B) (f i) j l - coeff μ A (f i) j l)
        L (𝓝 0) := by
      have hu := ht₀.mul_const (C ^ j / j.factorial * (C ^ l / l.factorial))
      rw [zero_mul] at hu
      refine squeeze_zero_norm' (hs.mono fun i h => ?_) hu
      exact (coeff_segment hm ha hb (hf i) h.1.le h.2 j l).trans
        (mul_le_mul_of_nonneg_left (hbound i j l) h.1.le)
    simpa only [sub_add_cancel,zero_add] using hd.add (hc j l)
  have hlim : Bound c C := fun j l =>
    le_of_tendsto (hc j l).norm (Eventually.of_forall fun i => hbase i j l)
  exact ⟨row_tendsto hC hmove he k, row_tendsto hC (Eventually.of_forall hbase) hc k,
    (hlim.row_entire hC k).continuous⟩

theorem first_add_tendsto (hm : RegularLaw μ) (ha : Valid A) (hb : Valid B) :
    Tendsto (fun t : ℝ => first μ (A + t • B)) (𝓝[>] 0) (𝓝 (first μ A)) := by
  obtain ⟨C,hC,hbound⟩ := bound_self hm (ha.add hb) (ha 0)
  have hc : Tracks (𝓝[>] (0 : ℝ)) μ A (fun _ => A 0) (coeff μ A (A 0)) :=
    fun _ _ => tendsto_const_nhds
  have hs := (segment_rows hm ha hb (fun _ => ha 0) hC (fun _ => hbound) hc tendsto_id 0).1
  refine first_of_series hm ha
    (eventually_mem_nhdsWithin.mono fun _ h => ha.segment hb (le_of_lt h)) ?_
  simpa only [row_zero,id_eq] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
