module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Crowd

/-! An ordinary label taken at a double label of the same sign is null for two double labels, item 8
of decay-vanish.md, section four. For coefficients on the diagonal and on the real axis the limit
of the polynomial of `Crowd` has a real part of both signs, which bounds the reading from both
sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The case of two double labels. -/
theorem exclude_pair (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (he : Expansion i j ν)
    (hn : Null i j ν) (hc : Constant i j ν) (hp : Positive i j ν) (hb : Bounded i j ν) :
    ExcludePair i j ν := by
  intro p q r ε L hε hr ha hpL hqL
  have H : Rule i j ν := ⟨he,hn,hc,hp,hb⟩
  have hpl : ‖p‖ < L := by linarith
  have hql : ‖q‖ < L := by linarith
  have ht (κ κ' : Kind) := reading_tame he hn hc hp hb (good_pair ha.symm hql hpl κ κ')
  obtain ⟨M₁,hM₁,h1⟩ := (ht (.double false) (.double true)).bound
  obtain ⟨M₂,hM₂,h2⟩ := (ht (.residue true false) (.residue false true)).bound
  obtain ⟨α₀,α₁,hα,h3⟩ := hp
  let M := M₁ + M₂
  let s := (2 * M + 1) / α₀ ^ 2 + 1
  have hM : 0 ≤ M := add_nonneg hM₁ hM₂
  have hs : 1 ≤ s := le_add_of_nonneg_left (by positivity)
  have hs' : 2 * M + 1 ≤ α₀ ^ 2 * s := by
    simp only [s]
    field_simp
    nlinarith [sq_nonneg α₀]
  have h4 : Tendsto (reading i j ν L [⟨q,0,.residue false false⟩,⟨p,0,.residue true true⟩]) near
      (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    have hσ := Real.sq_sqrt (zero_le_one.trans hs)
    have hc1 : ((Real.sqrt s : ℂ) * (1 + Complex.I)) ^ 2 = ((2 * s : ℝ) : ℂ) * Complex.I := by
      rw [mul_pow,← Complex.ofReal_pow,hσ]
      push_cast
      linear_combination (s : ℂ) * Complex.I_sq
    have hc2 : ((Real.sqrt s : ℂ) * (1 + Complex.I)) ^ 4 = ((-(4 * s ^ 2) : ℝ) : ℂ) := by
      rw [show 4 = 2 * 2 from rfl,pow_mul,hc1]
      push_cast
      linear_combination (4 * (s : ℂ) ^ 2) * Complex.I_sq
    have hc3 : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by rw [← Complex.ofReal_pow,hσ]
    have hc4 : (Real.sqrt s : ℂ) ^ 4 = ((s ^ 2 : ℝ) : ℂ) := by
      rw [show 4 = 2 * 2 from rfl,pow_mul,hc3]
      push_cast
      rfl
    have b1 := crowd_bound (a := (Real.sqrt s : ℂ) * (1 + Complex.I)) h hij H ha hpl hql
      (by simp) (half_pos hη)
    have b2 := crowd_bound (a := (Real.sqrt s : ℂ)) h hij H ha hpl hql (by simp)
      (half_pos hη)
    rw [hc1,hc2] at b1
    rw [hc3,hc4] at b2
    simp only [Complex.re_ofReal_mul,Complex.I_re,mul_zero,zero_mul,Complex.ofReal_re] at b1 b2
    filter_upwards [b1,b2,h1,h2,near_snd.eventually h3] with x g1 g2 g3 g4 g5
    generalize reading i j ν L [⟨q,0,.residue false false⟩,⟨p,0,.residue true true⟩] x = w at *
    generalize reading i j ν L [⟨q,0,.double false⟩,⟨p,0,.double true⟩] x = k at *
    generalize reading i j ν L [⟨q,0,.residue true false⟩,⟨p,0,.residue false true⟩] x = e at *
    generalize coefficient i j ν x.2 = α at *
    have g6 : α₀ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hα.le g5.1 2
    have g7 : (2 * M + 1) * s ≤ α ^ 2 * s ^ 2 := by
      calc (2 * M + 1) * s ≤ α₀ ^ 2 * s * s := by gcongr
        _ = α₀ ^ 2 * s ^ 2 := by ring
        _ ≤ _ := by gcongr
    have g8 := abs_le.mp g3
    have g9 := abs_le.mp g4
    have hMs : M ≤ M * s := le_mul_of_one_le_right hM hs
    have m1 : M₁ ≤ M := le_add_of_nonneg_right hM₂
    have m2 : M₂ ≤ M := le_add_of_nonneg_left hM₁
    have k1 : k + 0 + 4 * α ^ 2 * -(4 * s ^ 2) ≤ -1 := by nlinarith
    have k2 : 1 ≤ k + 4 * s * e + 4 * α ^ 2 * s ^ 2 := by nlinarith
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor
    · by_contra! hw
      nlinarith
    · by_contra! hw
      nlinarith
  have hV : Placed L r (place [⟨q,0,.residue false false⟩,⟨p,0,.residue true true⟩] 0) :=
    ⟨by simpa [place,Cell.point] using ha.symm,by simp [place,Cell.point,hpL,hqL]⟩
  have h5 := (reading_base (i := i) (j := j) hn (by simp) hε hr hV).neg.add h4
  rw [neg_zero,add_zero] at h5
  refine (near_const (f := fun R => read i j ν (spell L ε
    (place [⟨q,0,.residue false false⟩,⟨p,0,.residue true true⟩] 0)) R)
      (h5.congr fun x => by ring)).congr fun R => ?_
  simp only [spell,place,Cell.point,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    Kind.pieces,List.cons_append,List.nil_append,Nat.cast_zero,mul_zero,zero_smul,add_zero]
  exact read_perm (List.perm_append_comm (l₁ := [Piece.well false L ε q,Piece.pole false q])
    (l₂ := [Piece.well true L ε p,Piece.pole true p]))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
