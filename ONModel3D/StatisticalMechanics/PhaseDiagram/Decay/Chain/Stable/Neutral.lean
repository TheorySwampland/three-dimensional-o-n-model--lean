module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Form

/-! Words of cells with a charge vanish, and labels of different ranks may be added to a word of
base points, items 8 and 9 of decay-vanish.md, section four. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {L : ℕ}
  {T A B : List Cell} {r : ℝ}

/-- The charge of a content. -/
def Kind.charge : Kind → ℤ
  | .double t => if t then 2 else -2
  | .residue s t => (if s then 1 else -1) + if t then 2 else -2
  | .single t => if t then 1 else -1

theorem total_place (ε δ : ℝ) (R : ℕ) (T : List Cell) :
    total ((spell L ε (place T δ)).map (Piece.atom R)) = (T.map fun x => x.kind.charge).sum := by
  induction T with
  | nil => rfl
  | cons x T ih =>
    obtain ⟨c,n,κ⟩ := x
    rw [place,List.map_cons,spell_cons,List.map_append,total,List.map_append,List.sum_append]
    change _ + total ((spell L ε (place T δ)).map (Piece.atom R)) = _
    rw [ih,List.map_cons,List.sum_cons]
    congr 1
    cases κ <;> simp [Kind.pieces,Piece.atom,Atom.charge,Kind.charge,Piece.well]

/-- A word with a charge vanishes. -/
theorem reading_neutral (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hT : (T.map fun x => x.kind.charge).sum ≠ 0) (q : ℝ × ℕ) : reading i j ν L T q = 0 := by
  rw [reading,read,mean_neutral h hij (by rwa [total_place]),mul_zero]

/-- Labels of different ranks added to base points. -/
theorem good_append (hB : Good L B) (h0 : ∀ y ∈ B, y.rank = 0)
    (hA : A.Pairwise fun x y => x.rank ≠ y.rank)
    (h1 : ∀ x ∈ A, x.rank ≠ 0 ∧ (∃ t, x.kind = .single t) ∧ ‖x.base‖ < L) : Good L (A ++ B) := by
  refine ⟨List.pairwise_append.mpr ⟨hA.imp fun h2 h3 => absurd h3 h2,hB.apart,
    fun x hx y hy h2 => absurd (h2.trans (h0 y hy)) (h1 x hx).1⟩,fun x hx hr => ?_,
    fun x hx hr => ?_,fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact (h1 x hx).2.1
    · exact absurd (h0 x hx) hr
  · rcases List.mem_append.mp hx with hx | hx
    · exact absurd hr (h1 x hx).1
    · refine (hB.free x hx hr).imp fun a h2 y hy hr' => ?_
      rcases List.mem_append.mp hy with hy | hy
      · exact absurd hr' (h1 y hy).1
      · exact h2 y hy hr'
  · rcases List.mem_append.mp hx with hx | hx
    · exact (h1 x hx).2.2
    · exact hB.inside x hx

/-- Two base points. -/
theorem good_pair {p q : Space} (h : Apart r p q) (hp : ‖p‖ < L) (hq : ‖q‖ < L) (κ κ' : Kind) :
    Good L [⟨p,0,κ⟩,⟨q,0,κ'⟩] := by
  obtain ⟨a,ha⟩ : ∃ a : Fin 3, p a ≠ q a := by
    by_contra! h1
    exact h.1 (PiLp.ext h1)
  refine ⟨by simpa using h.1,by simp,fun x hx _ => ⟨a,fun y hy _ h1 => ?_⟩,by simp [hp,hq]⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl h1
  · exact ha
  · exact ha.symm
  · exact absurd rfl h1

/-- A limit which does not depend on the distance. -/
theorem near_const {f : ℕ → ℝ} {F : Filter ℝ} (h : Tendsto (fun q : ℝ × ℕ => f q.2) near F) :
    Tendsto f atTop F := by
  intro s hs
  have h1 : ∀ᶠ q : ℝ × ℕ in near, f q.2 ∈ s := h hs
  rw [near,eventually_curry_iff] at h1
  exact h1.exists.elim fun _ h2 => h2

/-- An eventual statement which does not depend on the distance. -/
theorem near_eventually {P : ℕ → Prop} (h : ∀ᶠ q : ℝ × ℕ in near, P q.2) : ∀ᶠ R in atTop, P R := by
  rw [near,eventually_curry_iff] at h
  exact h.exists.elim fun _ h2 => h2

theorem near_pos : ∀ᶠ q : ℝ × ℕ in near, 0 < q.1 := near_fst.eventually self_mem_nhdsWithin

theorem Tame.bound {f : ℝ × ℕ → ℝ} (h : Tame f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ q in near, |f q| ≤ M := by
  obtain ⟨M,hM,h1⟩ := Asymptotics.IsBigO.exists_nonneg h
  exact ⟨M,hM,h1.bound.mono fun q hq => by simpa using hq⟩

theorem reading_nil (x : ℝ × ℕ) : reading i j ν L [] x = 1 := by
  simp [reading,price,place,spell,read,mean,value]

/-- Products of a function with a conjugate have the same limit as those of their limits. -/
theorem small_conj {f f' g g' : ℝ × ℕ → ℂ} (hf : Tendsto (fun x => f x - f' x) near (𝓝 0))
    (hg : Tendsto (fun x => g x - g' x) near (𝓝 0)) (h1 : Tame f') (h2 : Tame g) :
    Tendsto (fun x => f x * conj (g x) - f' x * conj (g' x)) near (𝓝 0) := by
  have hc {k : ℝ × ℕ → ℂ} (hk : Tendsto k near (𝓝 0)) :
      Tendsto (fun x => conj (k x)) near (𝓝 0) := by
    have := (Complex.continuous_conj.tendsto 0).comp hk
    rw [map_zero] at this
    exact this
  have hd : Tame fun x => conj (g x) :=
    Asymptotics.IsBigO.of_norm_left ((Asymptotics.IsBigO.norm_left h2).congr_left fun x =>
      (RCLike.norm_conj (g x)).symm)
  have h3 := (small_mul hf hd).add (mul_small h1 (hc hg))
  rw [add_zero] at h3
  refine h3.congr fun x => ?_
  rw [map_sub]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
