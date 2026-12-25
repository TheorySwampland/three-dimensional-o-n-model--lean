module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Linear

/-! The residue of a double label against an ordinary label at another point, and two
ordinary labels, from the expansion and the constants, tensor/close.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p q : Space} {r ε : ℝ} {L : ℕ}

theorem read_nil (R : ℕ) : read i j ν [] R = 1 := by
  simp [read,mean,value]

theorem clear_nil : Clear [] := ⟨by simp,List.Pairwise.nil⟩

theorem free_nil (p : Space) (r : ℝ) : Free p r [] :=
  ⟨0,Fin.elim0,⟨fun k => k.elim0,by simp⟩,fun k => k.elim0,0,fun k => k.elim0⟩

theorem Apart.symm (h : Apart r p q) : Apart r q p :=
  ⟨h.1.symm,fun a => (h.2 a).imp Eq.symm fun h => by rwa [abs_sub_comm]⟩

theorem Apart.exists_axis (h : Apart r p q) : ∃ a : Fin 3, 4 * r < |p a - q a| := by
  obtain ⟨a,ha⟩ : ∃ a : Fin 3, p a ≠ q a := by
    by_contra! h1
    exact h.1 (PiLp.ext h1)
  exact ⟨a,(h.2 a).resolve_left ha⟩

/-- An ordinary label of sign `s` against one content at another point. -/
theorem expand_one (he : Expansion i j ν) (hε : 0 < ε) (h8 : 8 * ε ≤ r) (h : Apart r p q)
    (hp : ‖p‖ + r < L) (hq : ‖q‖ + r < L) (s : Bool) (κ : Kind) :
    Tendsto (fun R => read i j ν (.spot s p :: κ.pieces L ε q) R -
      ‖p - q‖⁻¹ * read i j ν (.well s L (4 * ε) q :: κ.pieces L ε q) R) atTop (𝓝 0) := by
  have h1 := he 1 ![q] ![κ] s p r ε (4 * ε) L hε le_rfl (by linarith)
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (fun k => by
      fin_cases k
      exact h) (h.exists_axis.imp fun a ha k => by
      fin_cases k
      exact ha) hp (fun k => by
      fin_cases k
      exact hq)
  have hw : word L ε ![q] ![κ] = κ.pieces L ε q := by
    simp [word,List.finRange_succ]
  rw [hw] at h1
  simpa only [Fin.sum_univ_one,Matrix.cons_val_zero] using h1

/-- The residue of a double label of sign `!s` against the ordinary label of sign `s`. -/
theorem spot_taken (he : Expansion i j ν) (hc : Constant i j ν) (hε : 0 < ε) (h8 : 8 * ε ≤ r)
    (h : Apart r p q) (hp : ‖p‖ + r < L) (hq : ‖q‖ + r < L) (s : Bool) :
    Tendsto (fun R => read i j ν (.spot s p :: taken (!s) L ε q) R -
      2 * coefficient i j ν R * ‖p - q‖⁻¹) atTop (𝓝 0) := by
  have h1 := expand_one he hε h8 h hp hq s (.residue s (!s))
  have h2 := (hc.double [] q r ε (4 * ε) s s (!s) L hε le_rfl (by linarith) (free_nil _ _)
    clear_nil hq).const_mul ‖p - q‖⁻¹
  rw [mul_zero] at h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun R => ?_
  have h4 : read i j ν (.well s L (4 * ε) q :: (Kind.residue s (!s)).pieces L ε q) R =
      read i j ν (.well s L ε q :: .well s L (4 * ε) q :: .pole (!s) q :: []) R :=
    read_perm (List.Perm.swap _ _ _)
  rw [h4,read_nil,ite_eq_left (by simp)]
  simp only [taken,Bool.not_not,Kind.pieces]
  ring

theorem spot_spot (he : Expansion i j ν) (hc : Constant i j ν) (hr : 0 < r)
    (h : Apart r p q) (hp : ‖p‖ + r < L) (hq : ‖q‖ + r < L) (s : Bool) :
    Tendsto (fun R => read i j ν [.spot s p,.spot (!s) q] R - ‖p - q‖⁻¹) atTop (𝓝 0) := by
  have h1 := expand_one he (ε := r / 8) (by positivity) (by linarith) h hp hq s (.single (!s))
  have h2 := (hc.single [] q r (4 * (r / 8)) s (!s) L (by positivity) (by linarith) (free_nil _ _)
    clear_nil hq).const_mul ‖p - q‖⁻¹
  rw [mul_zero] at h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun R => ?_
  rw [read_nil,ite_eq_left (by simp)]
  simp only [Kind.pieces]
  ring

/-- The form of the residue minus the ordinary label at two points. -/
def gap (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ) (p q : Space)
    (R : ℕ) : ℝ :=
  let α := coefficient i j ν R
  read i j ν (taken true L ε p ++ taken false L ε q) R -
    2 * α * read i j ν (.spot true p :: taken false L ε q) R -
    2 * α * read i j ν (.spot false q :: taken true L ε p) R +
    4 * α ^ 2 * read i j ν [.spot true p,.spot false q] R

/-- A bounded factor does not matter. -/
theorem tendsto_mul_zero {f g : ℕ → ℝ} {b : ℝ} (hf : ∀ᶠ R in atTop, ‖f R‖ ≤ b)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun R => f R * g R) atTop (𝓝 0) := by
  have h : Tendsto (fun R => b * ‖g R‖) atTop (𝓝 0) := by simpa using hg.norm.const_mul b
  refine squeeze_zero_norm' (hf.mono fun R hR => ?_) h
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)

theorem Positive.norm_le (hp : Positive i j ν) :
    ∃ b : ℝ, ∀ᶠ R in atTop, ‖coefficient i j ν R‖ ≤ b := by
  obtain ⟨a,b,ha,hab⟩ := hp
  refine ⟨b,hab.mono fun R hR => ?_⟩
  rw [Real.norm_of_nonneg (ha.le.trans hR.1)]
  exact hR.2

theorem gap_limit (he : Expansion i j ν) (hc : Constant i j ν) (hp' : Positive i j ν)
    (hε : 0 < ε) (h8 : 8 * ε ≤ r) (h : Apart r p q) (hp : ‖p‖ + r < L) (hq : ‖q‖ + r < L) :
    Tendsto (fun R => gap i j ν L ε p q R -
      (read i j ν (taken true L ε p ++ taken false L ε q) R -
        4 * coefficient i j ν R ^ 2 * ‖p - q‖⁻¹)) atTop (𝓝 0) := by
  obtain ⟨b,hbd⟩ := hp'.norm_le
  have hbd2 : ∀ᶠ R in atTop, ‖coefficient i j ν R ^ 2‖ ≤ b ^ 2 := hbd.mono fun R hR => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hR 2
  have h1 := tendsto_mul_zero hbd (spot_taken he hc hε h8 h hp hq true)
  have h2 := tendsto_mul_zero hbd (spot_taken he hc hε h8 h.symm hq hp false)
  have h3 := tendsto_mul_zero hbd2 (spot_spot he hc (by linarith) h hp hq true)
  have h4 := ((h1.const_mul (-2)).add (h2.const_mul (-2))).add (h3.const_mul 4)
  simp only [mul_zero,add_zero] at h4
  refine h4.congr fun R => ?_
  simp only [gap,Bool.not_true,Bool.not_false,norm_sub_rev q p]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
