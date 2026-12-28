module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! A zero at the charge-two collision is unaffected by a constant
change of field unit. Absence of an atom at the two-leg threshold
forces a strict thermal exponent gap, hence a uniform doubling gain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (WordBound)
open NonGaussian.Threshold (axial axial_pos)
open Crossing (Spectrum)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {Δ e : ℝ}

theorem double_smul (h : Collision.DoubleCollision Q) (c : ℝ) :
    Collision.DoubleCollision (Q.map (fun ω => c • ω)) := by
  intro x y hxy g k hg hk
  simp only [Collision.moment_map_smul, List.length_cons, List.length_nil]
  simpa only [mul_zero] using (h x y hxy g k hg hk).const_mul ((c : ℂ) ^ (2+2 : ℕ))

theorem cluster_wick (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) : WordBound Q := by
  obtain ⟨a,ha,hl⟩ := hQ
  exact WordBound.of_tendsto (Selection.probe_limit_of_tendsto hν hS hf ha hl)
    (Eventually.of_forall fun i => Compact.law_wordBound hν hS _ (a i))

theorem Detected.strict_lower (h : Detected Q Δ e) (hw : WordBound Q)
    (hn : ∀ μ : Spectrum, Radial Q Δ μ → μ .singlet {(2*Δ,0)} = 0) :
    2*Δ < e := by
  obtain ⟨L,μ,⟨d⟩,hd,hu,hl⟩ := h
  refine lt_of_le_of_ne (d.energy_lower hw hd hl) fun he => ?_
  have hp := d.atom_pos hw hd hu hl
  rw [← he, hn μ d] at hp
  exact lt_irrefl _ hp

theorem Recovers.axial_step (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : ∀ᶠ n in atTop, axial ν n ≤ 4 * axial ν (2*n) := by
  by_contra hn
  obtain ⟨v,hv,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨k,Q,Δ,e,_,_,_,hd,_,_,_,_,hg,_⟩ := h.doublings hν hf hv
  obtain ⟨_,_,⟨d⟩,_⟩ := hd
  have hh : (1 : ℝ) / 4 < 2 ^ (-2*Δ) := by
    have he : (1 : ℝ) / 4 = 2 ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_two]
      norm_num
    rw [he]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [d.upper])
  obtain ⟨i,hi⟩ := (hg.eventually_const_lt hh).exists
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (axial_pos hν _), one_mul, mul_comm] at hi
  exact hbad (k i) hi.le

/-- A pointwise strict gap suffices. The compactness argument uses a
different candidate gain at each offending integer. -/
theorem Recovers.two_step (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hs : ∀ Q ∈ clusterLaws ν S f, ∀ Δ e, Detected Q Δ e → 2*Δ < e) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/1000 ∧
      ∀ᶠ n in atTop, 2 ^ η * (Unit.p ν (2*n) / Unit.p ν n) < axial ν (2*n) / axial ν n := by
  let η (i : ℕ) := 1 / ((i : ℝ)+1) / 1000
  have hz : Tendsto η atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 1000
  by_contra hn
  have hb (i : ℕ) : ∃ᶠ n in atTop,
      ¬ (2 : ℝ) ^ (η i) * (Unit.p ν (2*n) / Unit.p ν n) < axial ν (2*n) / axial ν n := by
    refine not_eventually.mp fun he => hn ⟨η i,by unfold η; positivity,?_,he⟩
    unfold η
    exact div_le_div_of_nonneg_right
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])) (by norm_num)
  choose v hv hv' using fun i => (hb i).forall_exists_of_atTop i
  obtain ⟨k,Q,Δ,e,_,hk,hQ,hd,_,_,_,_,hg,ht⟩ :=
    h.doublings hν hf (tendsto_atTop_mono hv tendsto_id)
  have hlim := ((tendsto_const_nhds (x := (2 : ℝ))).rpow
    (hz.comp hk.tendsto_atTop) (.inl two_ne_zero)).mul ht
  have hh : (2 : ℝ) ^ (0 : ℝ) * 2 ^ (-e) < 2 ^ (-2*Δ) := by
    rw [Real.rpow_zero,one_mul,neg_mul]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg (hs Q hQ Δ e hd))
  obtain ⟨i,hi⟩ := (Tendsto.eventually_lt hlim hg hh).exists
  exact hv' (k i) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
