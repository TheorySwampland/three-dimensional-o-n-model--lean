module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! Smooth covariance identities pin down the box normalization
on a fixed limiting ray. The radius of the small test can go to
zero after the mesh limit, without control of a joint limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit

open MeasureTheory Filter Critical NonGaussian Threshold Scaling
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {t : ℝ} {f g : RealTest} {S : LatticeFamily}
    {n : ℕ} {μ : FieldLaw 2}

theorem Windows.bounds (h : Windows t f g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hn : 0 < n) (hb : 1 ≤ t*n) :
    let u := 2 * windowPair (law ν S (normalization hν) (reciprocal n hn)) 0 f g
    let m := gridMass (reciprocal n hn) f
    m ≤ price t * u ∧ u ≤ price t * m := by
  dsimp only
  rw [h.pair hν hS,h.mass hn,Finset.mul_sum,Finset.mul_sum]
  have hp := zero_lt_one.trans_le (one_le_price h.pos h.small)
  have hs := shell hν h.pos h.small hn hb
  obtain ⟨hi,ho⟩ := order h.pos hn
  have hc (x : Site) : 0 ≤ weight n f x :=
    mul_nonneg (by positivity) (h.nonneg _)
  constructor
  · refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : f (sample n x) = 0
    · simp [weight,hx]
    rw [mul_left_comm]
    apply le_mul_of_one_le_right (hc x)
    rw [← mul_div_assoc,one_le_div (boxSum_pos hν n)]
    exact (boxSum_mono hν ho).trans
      (hs.trans (mul_le_mul_of_nonneg_left (h.lower hν hn hx) hp.le))
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : f (sample n x) = 0
  · simp [weight,hx]
  rw [mul_comm (price t)]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (boxSum_pos hν n)).mpr ?_) (hc x)
  exact (h.upper hν hn hx).trans (hs.trans (mul_le_mul_of_nonneg_left (boxSum_mono hν hi) hp.le))

def Calibrates (μ : FieldLaw 2) : Prop :=
  ∀ {t : ℝ} {f g : RealTest}, Windows t f g →
    let u := 2 * windowPair μ 0 f g
    let m := ∫ x, f x
    m ≤ price t * u ∧ u ≤ price t * m

theorem calibrates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {N : ℕ → ℕ} (hn : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (hl : HasFieldLimit atTop
      (fun j => law ν S (normalization hν) (reciprocal (N j) (hn j))) μ) :
    Calibrates μ := by
  intro t f g h
  let a := fun j => reciprocal (N j) (hn j)
  have ha : Vanishing a :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hv : Tendsto (fun j => windowPair (law ν S (normalization hν) (a j)) 0 f g)
      atTop (𝓝 (windowPair μ 0 f g)) := by
    simpa only [mixedMoment,windowPair,Fin.prod_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one] using (hl.2 2 ![componentTest 0 f,componentTest 0 g]).2.2
  have hm := tendsto_gridMass ha f
  have hp := (tendsto_natCast_atTop_atTop.comp ht).const_mul_atTop h.pos
  have hb := (hp.eventually (eventually_ge_atTop 1)).mono fun j hj =>
    h.bounds hν hS (hn j) hj
  exact ⟨le_of_tendsto_of_tendsto hm ((hv.const_mul 2).const_mul _) (hb.mono fun _ hh => hh.1),
    le_of_tendsto_of_tendsto (hv.const_mul 2) (hm.const_mul _) (hb.mono fun _ hh => hh.2)⟩

private theorem pair_smul (μ : FieldLaw 2) (a : ℝ) (f g : RealTest) :
    windowPair (μ.map (fun ω => a • ω)) 0 f g = a^2 * windowPair μ 0 f g := by
  simpa only [mixedMoment,windowPair,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one] using mixedMoment_map_smul μ a ![componentTest 0 f,componentTest 0 g]

variable {a b : ℝ}

theorem Calibrates.compare (ha : Calibrates (μ.map (fun ω => a • ω)))
    (hb : Calibrates (μ.map (fun ω => b • ω))) : a^2 ≤ b^2 := by
  have ht := ((price_limit.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).pow 2).mul_const (b^2)
  rw [one_pow,one_mul] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/6 by norm_num))] with t ht hu
  obtain ⟨f,g,h⟩ := windows ht hu
  have hp := (ha h).2
  have hq := (hb h).1
  rw [pair_smul] at hp hq
  apply le_of_mul_le_mul_right _ h.positive
  have hr := zero_lt_one.trans_le (one_le_price h.pos h.small)
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg a),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ price t * b^2 by positivity)]

theorem Calibrates.unique (ha : Calibrates (μ.map (fun ω => a • ω)))
    (hb : Calibrates (μ.map (fun ω => b • ω))) (ha' : 0 ≤ a) (hb' : 0 ≤ b) :
    a = b :=
  (sq_eq_sq₀ ha' hb').mp (le_antisymm (Calibrates.compare ha hb) (Calibrates.compare hb ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit
end
