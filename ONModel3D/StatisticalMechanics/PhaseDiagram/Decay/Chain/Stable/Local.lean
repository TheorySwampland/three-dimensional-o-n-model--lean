module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Cell

/-! Limits of the words of cells, item 8 of decay-vanish.md, section four: first the radius
tends to infinity, then the distance `δ` tends to zero. The weighted readings are bounded, and a
label close to a base point is taken at this point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Asymptotics
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

/-- First the radius tends to infinity, then the distance tends to zero. -/
def near : Filter (ℝ × ℕ) := (𝓝[>] (0:ℝ)).curry atTop

/-- The weighted reading of a word of cells at the distance `q.1` and the radius `q.2`. -/
def reading {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ)
    (T : List Cell) (q : ℝ × ℕ) : ℝ :=
  price T q.1 * read i j ν (spell L (q.1 / 128) (place T q.1)) q.2

/-- Bounded in the double limit. -/
def Tame {E : Type*} [NormedAddCommGroup E] (f : ℝ × ℕ → E) : Prop := f =O[near] fun _ => (1:ℝ)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {L : ℕ}
  {T T' : List Cell} {x y : Cell} {s : Bool} {E : Type*} [NormedAddCommGroup E]

instance : near.NeBot := by
  refine ⟨fun h => ?_⟩
  have h1 : ∀ᶠ _ in near, False := h ▸ eventually_bot
  rw [near,eventually_curry_iff] at h1
  obtain ⟨δ,hδ⟩ := h1.exists
  exact hδ.exists.elim fun _ => id

theorem near_fst : Tendsto (fun q : ℝ × ℕ => q.1) near (𝓝[>] 0) :=
  tendsto_fst.mono_left curry_le_prod

theorem near_snd : Tendsto (fun q : ℝ × ℕ => q.2) near atTop :=
  tendsto_snd.mono_left curry_le_prod

theorem near_limit {f : ℝ × ℕ → ℝ} {F : Filter ℝ}
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), Tendsto (fun R => f (δ,R)) atTop F) : Tendsto f near F :=
  Tendsto.curry h

theorem Tame.of_small {f : ℝ × ℕ → E} {c : E} (h : Tendsto f near (𝓝 c)) : Tame f :=
  h.isBigO_one ℝ

theorem Tame.add {f g : ℝ × ℕ → E} (hf : Tame f) (hg : Tame g) : Tame fun q => f q + g q :=
  IsBigO.add hf hg

theorem Tame.mul {A : Type*} [NormedRing A] {f g : ℝ × ℕ → A} (hf : Tame f) (hg : Tame g) :
    Tame fun q => f q * g q := by
  have h := IsBigO.mul hf hg
  simp only [mul_one] at h
  exact h

theorem Tame.of_sub {f g : ℝ × ℕ → E} (h : Tendsto (fun q => f q - g q) near (𝓝 0))
    (hg : Tame g) : Tame f := by
  simpa only [sub_add_cancel] using (Tame.of_small h).add hg

theorem small_mul {A : Type*} [NormedRing A] {f g : ℝ × ℕ → A} (hf : Tendsto f near (𝓝 0))
    (hg : Tame g) : Tendsto (fun q => f q * g q) near (𝓝 0) := by
  have h := ((isLittleO_one_iff ℝ).mpr hf).mul_isBigO hg
  simp only [mul_one] at h
  exact (isLittleO_one_iff ℝ).mp h

theorem mul_small {A : Type*} [NormedRing A] {f g : ℝ × ℕ → A} (hf : Tame f)
    (hg : Tendsto g near (𝓝 0)) : Tendsto (fun q => f q * g q) near (𝓝 0) := by
  have h := IsBigO.mul_isLittleO hf ((isLittleO_one_iff ℝ).mpr hg)
  simp only [mul_one] at h
  exact (isLittleO_one_iff ℝ).mp h

theorem spell_perm (h : T.Perm T') (ε δ : ℝ) :
    (spell L ε (place T δ)).Perm (spell L ε (place T' δ)) := (h.map _).flatMap_right _

theorem price_perm (h : T.Perm T') (δ : ℝ) : price T δ = price T' δ := (h.map _).prod_eq

theorem price_cons (y : Cell) (T : List Cell) (δ : ℝ) : price (y :: T) δ = y.cost δ * price T δ := by
  simp [price]

theorem reading_perm (h : T.Perm T') : reading i j ν L T = reading i j ν L T' := by
  funext q
  rw [reading,reading,price_perm h,read_perm (spell_perm h _ _)]

theorem cost_pos (x : Cell) {δ : ℝ} (hδ : 0 < δ) : 0 < x.cost δ := by
  rw [Cell.cost]
  split_ifs with h
  · exact one_pos
  · have := Nat.pos_of_ne_zero h
    exact mul_pos (by positivity) norm_diagonal_pos

theorem cost_small (hx : x.rank ≠ 0) : Tendsto (fun q : ℝ × ℕ => x.cost q.1) near (𝓝 0) := by
  have h1 : Continuous fun δ : ℝ => x.cost δ := by
    simp only [Cell.cost,ite_eq_right hx]
    fun_prop
  have h2 := (h1.tendsto 0).comp (near_fst.mono_right nhdsWithin_le_nhds)
  simpa [Cell.cost,hx,Function.comp_def] using h2

theorem cost_tame (x : Cell) : Tame fun q => x.cost q.1 := by
  by_cases hx : x.rank = 0
  · simp only [Cell.cost,ite_eq_left hx]
    exact Tame.of_small tendsto_const_nhds
  · exact Tame.of_small (cost_small hx)

theorem coefficient_tame (hp : Positive i j ν) : Tame fun q => coefficient i j ν q.2 := by
  obtain ⟨a,b,ha,h⟩ := hp
  refine IsBigO.of_bound b ((near_snd.eventually h).mono fun q hq => ?_)
  rw [norm_one,mul_one,Real.norm_eq_abs,abs_of_pos (ha.trans_le hq.1)]
  exact hq.2

theorem factor_tame (hp : Positive i j ν) (s : Bool) (κ : Kind) :
    Tame fun q => κ.factor (coefficient i j ν q.2) s := by
  have h1 (c : ℝ) : Tame fun _ => c := Tame.of_small tendsto_const_nhds
  cases κ with
  | double t => exact h1 1
  | single t => exact h1 _
  | residue s' t =>
    simp only [Kind.factor]
    split_ifs
    · exact (h1 2).mul (coefficient_tame hp)
    · exact h1 0

/-- What remains of a cell after a label of sign `s` is taken at it. -/
def Cell.rest (s : Bool) (y : Cell) : List Cell :=
  (y.kind.rest s).map fun κ => ⟨y.base,y.rank,κ⟩

theorem Good.rest (h : Good L (y :: T)) (s : Bool) : Good L (y.rest s ++ T) := by
  obtain ⟨c,n,κ⟩ := y
  cases κ with
  | double t =>
    refine h.change ?_ _
    by_contra h1
    obtain ⟨t',h2⟩ := h.single _ List.mem_cons_self h1
    cases h2
  | single t => exact h.tail
  | residue s' t => exact h.tail

theorem price_rest (h : Good L (y :: T)) (s : Bool) (δ : ℝ) : price (y.rest s ++ T) δ = price T δ := by
  obtain ⟨c,n,κ⟩ := y
  cases κ with
  | double t =>
    have h0 : n = 0 := by
      by_contra h1
      obtain ⟨t',h2⟩ := h.single _ List.mem_cons_self h1
      cases h2
    simp [Cell.rest,Kind.rest,price,Cell.cost,h0]
  | single t => rfl
  | residue s' t => rfl

/-- The reading with a label of sign `s` taken at the cell `y` of the word. -/
def pull {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (s : Bool)
    (y : Cell) (T : List Cell) (q : ℝ × ℕ) : ℝ :=
  price T q.1 * read i j ν (.well s L (4 * (q.1 / 128)) (y.point q.1) ::
    spell L (q.1 / 128) (place T q.1)) q.2

theorem pull_perm (h : T.Perm T') : pull i j ν L s y T = pull i j ν L s y T' := by
  funext q
  rw [pull,pull,price_perm h,read_perm ((spell_perm h _ _).cons _)]

/-- A label taken at a cell. -/
theorem pull_limit (hn : Null i j ν) (hc : Constant i j ν) (h : Good L (y :: T)) (s : Bool) :
    Tendsto (fun q => pull i j ν L s y (y :: T) q -
      y.cost q.1 * (y.kind.factor (coefficient i j ν q.2) s * reading i j ν L (y.rest s ++ T) q))
        near (𝓝 0) := by
  refine near_limit (h.fit.mono fun δ hf => ?_)
  have h1 := spell_contract hn hc (ε := δ / 128) (r := δ / 16) (by linarith [hf.1])
    (by linarith) (Fit.placed h hf) (Fit.axis h hf) s
  have h2 := h1.const_mul (y.cost δ * price T δ)
  rw [mul_zero] at h2
  refine h2.congr fun R => ?_
  have h3 : (y.kind.rest s).map (fun κ' => (y.point δ,κ')) ++ T.map (fun x => (x.point δ,x.kind)) =
      place (y.rest s ++ T) δ := by
    simp [place,Cell.rest,Cell.point,Function.comp_def]
  have h4 : (y.point δ,y.kind) :: T.map (fun x => (x.point δ,x.kind)) = place (y :: T) δ := rfl
  rw [h3,h4,pull,reading,price_rest h,price_cons]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
