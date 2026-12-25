module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.JointLimit

/-! The mixed derivatives at zero of the polynomials truncated in both sign groups and of
the mean of the exponential source, continuity/cone-source.md. Both are read from the
same table; the truncation of order `n` has the extra factor `∏ (n - k) / n`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open Filter
open scoped Topology ComplexConjugate
open StatisticalMechanics.LeeYang (prior partition)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product

variable {I E A B : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq B] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {f : A → I → ℝ} {g : B → I → ℝ}

omit [Fintype A] [Fintype B] in
/-- The iterated partial derivatives in the variables of a list. -/
def mixed : List (A ⊕ B) → ((A ⊕ B → ℂ) → ℂ) → (A ⊕ B → ℂ) → ℂ
  | [], F => F
  | c :: l, F => fun w => deriv (fun t => mixed l F (Function.update w c t)) (w c)

/-- Differentiation under the complex mean. -/
theorem hasDerivAt_average {F F' : ℂ → (I → Spin N) → ℂ} (hF : ∀ t, Continuous (F t))
    (hF' : Continuous fun p : ℂ × (I → Spin N) => F' p.1 p.2)
    (h : ∀ t σ, HasDerivAt (fun s => F s σ) (F' t σ) t) (t : ℂ) :
    HasDerivAt (fun s => average u v J (F s)) (average u v J (F' t)) t := by
  have hc : Continuous fun σ : I → Spin N => (Real.exp (exchange u v J σ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_exchange (u := u) (v := v) (J := J) N))
  have hj : Continuous fun p : ℂ × (I → Spin N) =>
      F' p.1 p.2 * (Real.exp (exchange u v J p.2) : ℂ) := hF'.mul (hc.comp continuous_snd)
  obtain ⟨K, hK⟩ := ((isCompact_closedBall t 1).prod isCompact_univ).exists_bound_of_continuousOn
    hj.continuousOn
  have hi (G : (I → Spin N) → ℂ) (hG : Continuous G) : MeasureTheory.Integrable G (prior I N) :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := prior I N) (bound := fun _ => K)
    (F := fun s σ => F s σ * (Real.exp (exchange u v J σ) : ℂ))
    (F' := fun s σ => F' s σ * (Real.exp (exchange u v J σ) : ℂ)) (x₀ := t) (s := Metric.ball t 1)
    (Metric.ball_mem_nhds t one_pos) (.of_forall fun s => ((hF s).mul hc).aestronglyMeasurable)
    (hi _ ((hF t).mul hc)) ?_ ?_ (MeasureTheory.integrable_const K) ?_).2.div_const _
  · exact (hj.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact .of_forall fun σ s hs => hK (s, σ) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ σ⟩
  · exact .of_forall fun σ s _ => (h s σ).mul_const _

/-- The integrand after the derivatives of a list, for the truncation of order `n`. -/
def cutoff (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ) (n : ℕ) (l : List (A ⊕ B))
    (w : A ⊕ B → ℂ) (σ : I → Spin N) : ℂ :=
  (l.map fun c => leg i j f g c σ).prod * ∏ c, (1 + w c / n * leg i j f g c σ) ^ (n - l.count c)

/-- The integrand after the derivatives of a list, for the exponential. -/
def full (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ) (l : List (A ⊕ B))
    (w : A ⊕ B → ℂ) (σ : I → Spin N) : ℂ :=
  (l.map fun c => leg i j f g c σ).prod * Complex.exp (∑ c, w c * leg i j f g c σ)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem continuous_word (l : List (A ⊕ B)) :
    Continuous fun σ : I → Spin N => (l.map fun c => leg i j f g c σ).prod := by
  induction l with
  | nil => exact continuous_const
  | cons c l ih => exact (continuous_leg i j f g c).mul ih

theorem continuous_cutoff (n : ℕ) (l : List (A ⊕ B)) :
    Continuous fun p : (A ⊕ B → ℂ) × (I → Spin N) => cutoff i j f g n l p.1 p.2 :=
  ((continuous_word l).comp continuous_snd).mul (continuous_finsetProd _ fun c _ =>
    (continuous_const.add ((((continuous_apply c).comp continuous_fst).div_const _).mul
      ((continuous_leg i j f g c).comp continuous_snd))).pow _)

omit [DecidableEq A] [DecidableEq B] in
theorem continuous_full (l : List (A ⊕ B)) :
    Continuous fun p : (A ⊕ B → ℂ) × (I → Spin N) => full i j f g l p.1 p.2 :=
  ((continuous_word l).comp continuous_snd).mul (continuous_finsetSum _ fun c _ =>
    ((continuous_apply c).comp continuous_fst).mul
      ((continuous_leg i j f g c).comp continuous_snd)).cexp

theorem cutoff_deriv (n : ℕ) (l : List (A ⊕ B)) (w : A ⊕ B → ℂ) (c : A ⊕ B) (σ : I → Spin N)
    (t : ℂ) : HasDerivAt (fun s => cutoff i j f g n l (Function.update w c s) σ)
      (((n - l.count c : ℕ) / n : ℂ) * cutoff i j f g n (c :: l) (Function.update w c t) σ) t := by
  let R := ∏ d ∈ Finset.univ.erase c, (1 + w d / n * leg i j f g d σ) ^ (n - l.count d)
  have hs (l' : List (A ⊕ B)) (hl : ∀ d ≠ c, l'.count d = l.count d) (s : ℂ) :
      ∏ d, (1 + Function.update w c s d / n * leg i j f g d σ) ^ (n - l'.count d) =
        (1 + s / n * leg i j f g c σ) ^ (n - l'.count c) * R := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun d hd => ?_
    have := (Finset.mem_erase.mp hd).1
    rw [Function.update_of_ne this, hl d this]
  have hd : HasDerivAt (fun s : ℂ => 1 + s / n * leg i j f g c σ) (1 / n * leg i j f g c σ) t :=
    (((hasDerivAt_id t).div_const _).mul_const _).const_add 1
  have h := (((hd.pow (n - l.count c)).mul_const R).const_mul
    (l.map fun c => leg i j f g c σ).prod)
  simp only [cutoff]
  simp only [hs l fun _ _ => rfl]
  convert h using 1
  rw [hs (c :: l) (fun d hd => List.count_cons_of_ne hd.symm) t, List.count_cons_self, List.map_cons,
    List.prod_cons, Nat.sub_succ']
  ring

omit [DecidableEq A] [DecidableEq B] in
theorem full_deriv [DecidableEq A] [DecidableEq B] (l : List (A ⊕ B)) (w : A ⊕ B → ℂ) (c : A ⊕ B)
    (σ : I → Spin N) (t : ℂ) :
    HasDerivAt (fun s => full i j f g l (Function.update w c s) σ)
      (full i j f g (c :: l) (Function.update w c t) σ) t := by
  let R := ∑ d ∈ Finset.univ.erase c, w d * leg i j f g d σ
  have hs (s : ℂ) : ∑ d, Function.update w c s d * leg i j f g d σ = s * leg i j f g c σ + R := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun d hd => by rw [Function.update_of_ne (Finset.mem_erase.mp hd).1]
  have h := ((((hasDerivAt_id' t).mul_const (leg i j f g c σ)).add_const R).cexp).const_mul
    (l.map fun c => leg i j f g c σ).prod
  simp only [full, hs, List.map_cons, List.prod_cons]
  convert h using 1
  ring

omit [Fintype I] [Fintype A] [Fintype B] in
/-- One variable moves, the spins are a parameter. -/
theorem continuous_shift (w : A ⊕ B → ℂ) (c : A ⊕ B) :
    Continuous fun p : ℂ × (I → Spin N) =>
      ((Function.update w c p.1, p.2) : (A ⊕ B → ℂ) × (I → Spin N)) :=
  ((continuous_update (A := fun _ : A ⊕ B => ℂ) c).comp
    (continuous_const.prodMk continuous_fst)).prodMk continuous_snd

/-- The numerical factor of the derivatives of a list. -/
def loss (n : ℕ) : List (A ⊕ B) → ℂ
  | [] => 1
  | c :: l => loss n l * ((n - l.count c : ℕ) / n)

theorem mixed_joint (n : ℕ) (l : List (A ⊕ B)) : mixed l (joint u v J i j f g n) =
    fun w => loss n l * average u v J (cutoff i j f g n l w) := by
  induction l with
  | nil =>
    funext w
    rw [mixed, loss, one_mul, joint]
    exact congrArg (average u v J) (funext fun σ => by
      simp only [cutoff, List.map_nil, List.prod_nil, List.count_nil, Nat.sub_zero, one_mul])
  | cons c l ih =>
    funext w
    have h1 (t : ℂ) : Continuous fun σ : I → Spin N =>
        cutoff i j f g n l (Function.update w c t) σ :=
      Continuous.comp (g := fun p : (A ⊕ B → ℂ) × (I → Spin N) => cutoff i j f g n l p.1 p.2)
        (f := fun σ => (Function.update w c t, σ)) (continuous_cutoff n l)
          (continuous_const.prodMk continuous_id)
    have h2 : Continuous fun p : ℂ × (I → Spin N) =>
        cutoff i j f g n (c :: l) (Function.update w c p.1) p.2 :=
      Continuous.comp (g := fun p : (A ⊕ B → ℂ) × (I → Spin N) => cutoff i j f g n (c :: l) p.1 p.2)
        (f := fun p : ℂ × (I → Spin N) => (Function.update w c p.1, p.2))
          (continuous_cutoff n (c :: l)) (continuous_shift w c)
    have h := (hasDerivAt_average (u := u) (v := v) (J := J)
      (F := fun s => cutoff i j f g n l (Function.update w c s))
      (F' := fun t σ => ((n - l.count c : ℕ) / n : ℂ) *
        cutoff i j f g n (c :: l) (Function.update w c t) σ)
      h1 (continuous_const.mul h2)
      (fun t σ => cutoff_deriv n l w c σ t) (w c)).const_mul (loss n l)
    rw [mixed, ih]
    refine h.deriv.trans ?_
    rw [average_const_mul, Function.update_eq_self, loss, mul_assoc]

theorem mixed_total (l : List (A ⊕ B)) : mixed l (total u v J i j f g) =
    fun w => average u v J (full i j f g l w) := by
  induction l with
  | nil =>
    funext w
    rw [mixed, total]
    exact congrArg (average u v J) (funext fun σ => by
      simp only [full, List.map_nil, List.prod_nil, one_mul])
  | cons c l ih =>
    funext w
    have h1 (t : ℂ) : Continuous fun σ : I → Spin N =>
        full i j f g l (Function.update w c t) σ :=
      Continuous.comp (g := fun p : (A ⊕ B → ℂ) × (I → Spin N) => full i j f g l p.1 p.2)
        (f := fun σ => (Function.update w c t, σ)) (continuous_full l)
          (continuous_const.prodMk continuous_id)
    have h2 : Continuous fun p : ℂ × (I → Spin N) =>
        full i j f g (c :: l) (Function.update w c p.1) p.2 :=
      Continuous.comp (g := fun p : (A ⊕ B → ℂ) × (I → Spin N) => full i j f g (c :: l) p.1 p.2)
        (f := fun p : ℂ × (I → Spin N) => (Function.update w c p.1, p.2))
          (continuous_full (c :: l)) (continuous_shift w c)
    have h := hasDerivAt_average (u := u) (v := v) (J := J)
      (F := fun s => full i j f g l (Function.update w c s))
      (F' := fun t σ => full i j f g (c :: l) (Function.update w c t) σ)
      h1 h2
      (fun t σ => full_deriv l w c σ t) (w c)
    rw [mixed, ih]
    refine h.deriv.trans ?_
    rw [Function.update_eq_self]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
