module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Tower

/-! The double limit of the polynomial of a tower, item 9 of decay-vanish.md, section four. Only
the words of total charge zero remain. After division by the product of the leading coefficients
they are a quadratic form in the inverse coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

/-- The charge of a word of cells. -/
def weight (T : List Cell) : ℤ := (T.map fun x => x.kind.charge).sum

/-- The product of the leading coefficients. -/
def scale (γ : ℂ) (l : List (Space × ℂ)) : ℂ := (l.map fun v => γ * v.2 ^ 2).prod

/-- The sum over the pairs of a list. -/
def pairs {X : Type*} (g : X → X → ℂ) : List X → ℂ
  | [] => 0
  | v :: l => (l.map (g v)).sum + pairs g l

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {L M : ℕ}
  {T : List Cell} {l : List (Space × ℂ)} {γ b : ℂ} {p : Space}

theorem weight_cons (x : Cell) (T : List Cell) : weight (x :: T) = x.kind.charge + weight T := by
  simp [weight]

theorem scale_cons (γ : ℂ) (v : Space × ℂ) (l : List (Space × ℂ)) :
    scale γ (v :: l) = γ * v.2 ^ 2 * scale γ l := by simp [scale]

variable (h : Threshold.BoundaryState β ν) (hij : i ≠ j)

include h hij in
theorem lift_low (hT : weight T < 0) (x : ℝ × ℕ) : lift i j ν L γ l T x = 0 := by
  induction l generalizing T with
  | nil => rw [lift,reading_neutral h hij hT.ne,Complex.ofReal_zero]
  | cons v l ih =>
    rw [lift,ih (by rw [weight_cons]; simp only [Kind.charge]; simp; omega),
      ih (by rw [weight_cons]; simp only [Kind.charge]; simp; omega),ih hT]
    ring

include h hij in
theorem lift_zero (hT : weight T = 0) (x : ℝ × ℕ) :
    lift i j ν L γ l T x = scale γ l * reading i j ν L T x := by
  induction l with
  | nil => simp [lift,scale]
  | cons v l ih =>
    rw [lift,lift_low h hij (by rw [weight_cons,hT]; simp [Kind.charge]),
      lift_low h hij (by rw [weight_cons,hT]; simp [Kind.charge]),ih,scale_cons]
    ring

include h hij in
theorem lift_one (hγ : γ ≠ 0) (hl : ∀ v ∈ l, v.2 ≠ 0) (hT : weight T = 1) (x : ℝ × ℕ) :
    lift i j ν L γ l T x = scale γ l * (l.map fun v => v.2⁻¹ / γ *
      (reading i j ν L (⟨v.1,0,.residue true false⟩ :: T) x : ℂ)).sum := by
  induction l with
  | nil =>
    rw [lift,reading_neutral h hij (by change weight T ≠ 0; omega)]
    simp
  | cons v l ih =>
    have h0 := hl v List.mem_cons_self
    rw [lift,lift_low h hij (by rw [weight_cons,hT]; simp [Kind.charge]),
      lift_zero h hij (by rw [weight_cons,hT]; simp [Kind.charge]),
      ih fun u hu => hl u (List.mem_cons_of_mem _ hu),scale_cons,List.map_cons,List.sum_cons]
    field_simp
    ring

include h hij in
theorem lift_two (hγ : γ ≠ 0) (hl : ∀ v ∈ l, v.2 ≠ 0) (hT : weight T = 2) (x : ℝ × ℕ) :
    lift i j ν L γ l T x = scale γ l * ((l.map fun v => v.2⁻¹ ^ 2 / γ *
      (reading i j ν L (⟨v.1,0,.double false⟩ :: T) x : ℂ)).sum +
        pairs (fun v u => v.2⁻¹ / γ * (u.2⁻¹ / γ * (reading i j ν L (⟨u.1,0,.residue true false⟩ ::
          ⟨v.1,0,.residue true false⟩ :: T) x : ℂ))) l) := by
  induction l with
  | nil =>
    rw [lift,reading_neutral h hij (by change weight T ≠ 0; omega)]
    simp [pairs]
  | cons v l ih =>
    have h0 := hl v List.mem_cons_self
    have hl' : ∀ v ∈ l, v.2 ≠ 0 := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    rw [lift,lift_zero h hij (by rw [weight_cons,hT]; simp [Kind.charge]),
      lift_one h hij hγ hl' (by rw [weight_cons,hT]; simp [Kind.charge]),ih hl',scale_cons,
      List.map_cons,List.sum_cons,pairs,List.sum_map_mul_left]
    have key (s d e k p : ℂ) : s * d + v.2 * (s * e) + γ * v.2 ^ 2 * (s * (k + p)) =
        γ * v.2 ^ 2 * s * (v.2⁻¹ ^ 2 / γ * d + k + (v.2⁻¹ / γ * e + p)) := by
      field_simp
      ring
    exact key _ _ _ _ _

/-- The labels near all points. -/
def fan (M : ℕ) (p : Space) (b : ℂ) (l : List (Space × ℂ)) : List (ℂ × Cell) :=
  column p (ladder M 0 b false) ++ tower M (0 + M) l

/-- The quadratic form in front of the double label. -/
def upper {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (γ b : ℂ)
    (p : Space) (l : List (Space × ℂ)) (x : ℝ × ℕ) : ℂ :=
  γ * b ^ 2 + b * (l.map fun v => v.2⁻¹ / γ * (reading i j ν L
    [⟨v.1,0,.residue true false⟩,⟨p,0,.residue false true⟩] x : ℂ)).sum +
      (l.map fun v => v.2⁻¹ ^ 2 / γ * (reading i j ν L
        [⟨v.1,0,.double false⟩,⟨p,0,.double true⟩] x : ℂ)).sum +
      pairs (fun v u => v.2⁻¹ / γ * (u.2⁻¹ / γ * (reading i j ν L [⟨u.1,0,.residue true false⟩,
        ⟨v.1,0,.residue true false⟩,⟨p,0,.double true⟩] x : ℂ))) l

/-- The linear form in front of the ordinary label. -/
def lower {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (γ b : ℂ)
    (p : Space) (l : List (Space × ℂ)) (x : ℝ × ℕ) : ℂ :=
  b + (l.map fun v => v.2⁻¹ / γ * (reading i j ν L
    [⟨v.1,0,.residue true false⟩,⟨p,0,.single true⟩] x : ℂ)).sum

theorem fan_rank {q : ℂ × Cell} (hq : q ∈ tower M (0 + M) l) : q.2.rank ≠ 0 := by
  have := (tower_mem hq).1
  omega

theorem ladder_rank {q : ℂ × ℕ × Bool} (hq : q ∈ ladder M 0 b false) : q.2.1 ≠ 0 := by
  have := (ladder_mem hq).2.1
  omega

theorem fan_right {κ : Kind} (hg : Good L (cells (fan M p b l) ++ ⟨p,0,κ⟩ :: poles l)) (κ' : Kind) :
    Good L (cells (tower M (0 + M) l) ++ (poles l ++ [⟨p,0,κ'⟩])) := by
  have h2 : Good L (cells (tower M (0 + M) l) ++ ⟨p,0,κ⟩ :: poles l) := by
    refine hg.sub ?_
    rw [show cells (fan M p b l) = cells (column p (ladder M 0 b false)) ++
      cells (tower M (0 + M) l) from List.map_append,List.append_assoc]
    exact List.sublist_append_right _ _
  exact (((h2.perm (perm_cells _ _ _).symm).change rfl κ').perm (perm_cells _ _ _)).perm
    ((List.perm_append_singleton _ _).symm.append_left _)

theorem fan_nil {κ : Kind} (hg : Good L (cells (fan M p b l) ++ ⟨p,0,κ⟩ :: poles l)) :
    Good L (cells (tower M (0 + M) l) ++ (poles l ++ [])) := by
  refine (fan_right hg κ).sub ?_
  exact (List.Sublist.append_left (List.nil_sublist _) _).append_left _

variable (H : Rule i j ν)

include h hij H in
/-- The limit with a double label at the first point. -/
theorem fan_double (hM : 1 < M) (hl : ∀ v ∈ l, v.2 ≠ 0)
    (hg : Good L (cells (fan M p b l) ++ ⟨p,0,.double true⟩ :: poles l)) :
    Tendsto (fun x => gen i j ν L (fan M p b l) (⟨p,0,.double true⟩ :: poles l) x -
      scale ((1 - 1 / M) * coefficient i j ν x.2) l *
        upper i j ν L ((1 - 1 / M) * coefficient i j ν x.2) b p l x) near (𝓝 0) := by
  have h1 := column_double H hg (fun q hq => ladder_rank hq) fun q hq => fan_rank hq
  have h2 (κ : Kind) := tower_limit H (T := [⟨p,0,κ⟩]) (by omega) (fan_right hg κ)
  have h3 := mul_small ((const_tame ((1 - 1 / M) * b ^ 2)).mul (coefficient_tame H.positive).ofReal)
    (tower_limit H (T := []) (by omega) (fan_nil hg))
  have h4 := ((h1.add (h2 (.double true))).add (((h2 (.residue false true)).const_mul
    b).trans_eq (by rw [mul_zero]))).add h3
  rw [add_zero,add_zero,add_zero] at h4
  refine h4.congr' ?_
  obtain ⟨α₀,α₁,hα,h5⟩ := H.positive
  filter_upwards [near_snd.eventually h5] with x h6
  have h7 : ((1 - 1 / M) * coefficient i j ν x.2 : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (hα.trans_le h6.1).ne')
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sub_ne_zero,ne_comm,Ne,div_eq_one_iff_eq this]
    exact_mod_cast hM.ne
  rw [show linear true (ladder M 0 b false) = 0 from linear_ladder_other (s := false)]
  simp only [Bool.not_true,linear_ladder (Nat.zero_lt_of_lt hM)]
  rw [gen_perm (S := tower M (0 + M) l)
      (List.perm_append_singleton (⟨p,0,.double true⟩ : Cell) (poles l)).symm,
    gen_perm (S := tower M (0 + M) l)
      (List.perm_append_singleton (⟨p,0,.residue false true⟩ : Cell) (poles l)).symm,
    lift_two h hij h7 hl (by simp [weight,Kind.charge]),
    lift_one h hij h7 hl (by simp [weight,Kind.charge]),lift_zero h hij (T := []) rfl,reading_nil,
    List.append_nil,upper]
  simp only [fan,Complex.ofReal_one]
  linear_combination (-(coefficient i j ν x.2 : ℂ) * gen i j ν L (tower M (0 + M) l)
    (poles l) x) * square_ladder (n := 0) (a := b) (s := false) (Nat.zero_lt_of_lt hM)

include h hij H in
/-- The limit with an ordinary label at the first point. -/
theorem fan_single (hM : 1 < M) (hl : ∀ v ∈ l, v.2 ≠ 0)
    (hg : Good L (cells (fan M p b l) ++ ⟨p,0,.single true⟩ :: poles l)) :
    Tendsto (fun x => gen i j ν L (fan M p b l) (⟨p,0,.single true⟩ :: poles l) x -
      scale ((1 - 1 / M) * coefficient i j ν x.2) l *
        lower i j ν L ((1 - 1 / M) * coefficient i j ν x.2) b p l x) near (𝓝 0) := by
  have h1 := column_single H hg (fun q hq => ladder_rank hq) fun q hq => fan_rank hq
  have h2 := tower_limit H (T := [⟨p,0,.single true⟩]) (by omega) (fan_right hg _)
  have h3 := (tower_limit H (T := []) (by omega) (fan_nil hg)).const_mul b
  rw [mul_zero] at h3
  have h4 := (h1.add h2).add h3
  rw [add_zero,add_zero] at h4
  refine h4.congr' ?_
  obtain ⟨α₀,α₁,hα,h5⟩ := H.positive
  filter_upwards [near_snd.eventually h5] with x h6
  have h7 : ((1 - 1 / M) * coefficient i j ν x.2 : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (hα.trans_le h6.1).ne')
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sub_ne_zero,ne_comm,Ne,div_eq_one_iff_eq this]
    exact_mod_cast hM.ne
  simp only [Bool.not_true,linear_ladder (Nat.zero_lt_of_lt hM)]
  rw [gen_perm (S := tower M (0 + M) l)
      (List.perm_append_singleton (⟨p,0,.single true⟩ : Cell) (poles l)).symm,
    lift_one h hij h7 hl (by simp [weight,Kind.charge]),lift_zero h hij (T := []) rfl,reading_nil,
    List.append_nil,lower]
  simp only [fan,Complex.ofReal_one]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
