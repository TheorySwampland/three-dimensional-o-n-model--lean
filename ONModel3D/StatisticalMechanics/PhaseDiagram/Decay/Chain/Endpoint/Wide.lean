module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Uniform
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Stair

/-! Uniform bounds of the normalized words of endpoint.md for points at a fixed distance from
each other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε : ℝ} {L n : ℕ} {c d : List Space}

/-- Points in the box at mutual distances larger than `4 ε`. -/
def Wide (L : ℕ) (ε : ℝ) (c : List Space) : Prop :=
  (∀ p ∈ c, ‖p‖ + 2 * ε < L) ∧ c.Pairwise fun p q => 4 * ε < ‖p - q‖

theorem Wide.sublist (h : Wide L ε c) (hd : d.Sublist c) : Wide L ε d :=
  ⟨fun p hp => h.1 p (hd.subset hp),h.2.sublist hd⟩

theorem Wide.perm (h : Wide L ε c) (hp : c.Perm d) : Wide L ε d :=
  ⟨fun p hq => h.1 p (hp.mem_iff.mpr hq),h.2.perm hp fun h => by rwa [norm_sub_rev]⟩

theorem wide_uniform (hb : Bounded i j ν) (hε : 0 < ε) (L : ℕ) (κ : Fin n → Kind) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℕ in atTop, ∀ c : Fin n → Space, Wide L ε (List.ofFn c) →
      |read i j ν (word L ε c κ) R| ≤ M := by
  obtain ⟨M,h1⟩ := word_uniform hb hε L κ
  refine ⟨|M|,abs_nonneg M,h1.mono fun R hR c hc => (hR c (fun k => hc.1 _ (List.mem_ofFn.mpr ⟨k,rfl⟩))
    fun k l hkl => ?_).trans (le_abs_self M)⟩
  have h2 := List.pairwise_ofFn.mp hc.2
  rcases lt_or_gt_of_ne hkl with h3 | h3
  · exact h2 h3
  · rw [norm_sub_rev]
    exact h2 h3

theorem sway_uniform (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) (L : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℕ in atTop, ∀ p q : Space, Wide L ε [p,q] →
      |sway i j ν L ε R p q| ≤ M := by
  obtain ⟨M,hM,h1⟩ := wide_uniform (hf.bounded h hij) hε L ![.residue false true,.residue true false]
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  refine ⟨2 * L * M / (4 * A ^ 2),by positivity,?_⟩
  filter_upwards [h1,hp] with R h1 h2 p q hw
  have h3 := h1 ![p,q] (by simpa using hw)
  have h4 : read i j ν (word L ε ![p,q] ![.residue false true,.residue true false]) R =
      link i j ν L ε R p q := by simp [word,List.finRange_succ,Kind.pieces,link,taken]
  rw [h4] at h3
  have hα := hA.trans_le h2.1
  have h5 : ‖p - q‖ ≤ 2 * L := by
    have h6 := hw.1 p (by simp)
    have h7 := hw.1 q (by simp)
    linarith [norm_sub_le p q]
  rw [sway,abs_div,abs_of_pos (by positivity : 0 < 4 * coefficient i j ν R ^ 2),abs_mul,abs_norm]
  gcongr
  exact h2.1

theorem sweep_uniform (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) (L : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℕ in atTop, ∀ m p q : Space, Wide L ε [m,p,q] →
      |sweep i j ν L ε R m p q| ≤ M := by
  obtain ⟨M,hM,h1⟩ := wide_uniform (hf.bounded h hij) hε L
    ![.double true,.residue true false,.residue true false]
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  refine ⟨2 * L * (2 * L) * M / (8 * A ^ 3),by positivity,?_⟩
  filter_upwards [h1,hp] with R h1 h2 m p q hw
  have h3 := h1 ![m,p,q] (by simpa using hw)
  have h4 : read i j ν (word L ε ![m,p,q] ![.double true,.residue true false,.residue true false]) R =
      fork i j ν L ε R m p q := by simp [word,List.finRange_succ,Kind.pieces,fork,taken]
  rw [h4] at h3
  have hα := hA.trans_le h2.1
  have h5 := hw.1 m (by simp)
  have h6 := hw.1 p (by simp)
  have h7 := hw.1 q (by simp)
  have h8 : ‖m - p‖ ≤ 2 * L := by linarith [norm_sub_le m p]
  have h9 : ‖m - q‖ ≤ 2 * L := by linarith [norm_sub_le m q]
  rw [sweep,abs_div,abs_of_pos (by positivity : 0 < 8 * coefficient i j ν R ^ 3),abs_mul,abs_mul,
    abs_norm,abs_norm]
  gcongr
  exact h2.1

theorem swing_uniform (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) (L : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℕ in atTop, ∀ a b x y : Space,
      Wide L ε [a,b,x,y] → |swing i j ν R a b x y| ≤ M := by
  obtain ⟨M,hM,h1⟩ := wide_uniform (hf.bounded h hij) hε L
    ![.single false,.single true,.double true,.double false]
  refine ⟨M + M,by positivity,h1.mono fun R h1 a b x y hw => ?_⟩
  have h3 (a b : Space) (hw : Wide L ε [a,b,x,y]) := h1 ![a,b,x,y] (by simpa using hw)
  have h4 (a b : Space) : read i j ν (word L ε ![a,b,x,y]
      ![.single false,.single true,.double true,.double false]) R = _ :=
    (congrArg (fun W => read i j ν W R) (by simp [word,List.finRange_succ,Kind.pieces] :
      word L ε ![a,b,x,y] ![.single false,.single true,.double true,.double false] =
        [.spot false a,.spot true b,.pole true x,.pole false y])).trans (mean_pair h hij R _ _ _ _)
  have h5 := h3 a b hw
  have h6 := h3 b a (hw.perm (.swap _ _ _))
  rw [h4] at h5 h6
  rw [swing,turn,sub_div,abs_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h5 h6)

theorem cost_uniform (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) (L : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℕ in atTop, ∀ a b x y z : Space,
      Wide L ε [a,b,x,y,z] → |cost i j ν R a b x y z| ≤ M := by
  obtain ⟨M,hM,h1⟩ := wide_uniform (hf.bounded h hij) hε L
    ![.single false,.single false,.double false,.double true,.double true]
  refine ⟨M + M + M,by positivity,h1.mono fun R h1 a b x y z hw => ?_⟩
  have h3 (x y z : Space) (hw : Wide L ε [a,b,x,y,z]) := h1 ![a,b,x,y,z] (by simpa using hw)
  have h4 (x y z : Space) : read i j ν (word L ε ![a,b,x,y,z]
      ![.single false,.single false,.double false,.double true,.double true]) R = _ :=
    (congrArg (fun W => read i j ν W R) (by simp [word,List.finRange_succ,Kind.pieces] :
      word L ε ![a,b,x,y,z] ![.single false,.single false,.double false,.double true,.double true] =
        [.spot false a,.spot false b,.pole false x,.pole true y,.pole true z])).trans
          (mean_order h hij R _ _ _ _ _)
  have h5 := h3 x y z hw
  have h6 := h3 y x z (hw.perm (((List.Perm.swap _ _ _).cons _).cons _))
  have h7 := h3 z x y (hw.perm (((List.perm_append_comm (l₁ := [x,y]) (l₂ := [z])).cons _).cons _))
  rw [h4] at h5 h6 h7
  rw [cost,third,div_right_comm,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  refine (div_le_self (abs_nonneg _) (by norm_num)).trans ?_
  rw [add_div,add_div]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h5 h6)) h7)

theorem mass_uniform (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hε : 0 < ε) (L : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℕ in atTop, ∀ a b x : Space,
      Wide L ε [a,b,x] → |mass i j ν R a b x| ≤ M := by
  obtain ⟨M,hM,h1⟩ := wide_uniform (hf.bounded h hij) hε L ![.single true,.single true,.double false]
  refine ⟨M,hM,h1.mono fun R h1 a b x hw => ?_⟩
  have h5 := h1 ![a,b,x] (by simpa using hw)
  have h4 : read i j ν (word L ε ![a,b,x] ![.single true,.single true,.double false]) R = _ :=
    (congrArg (fun W => read i j ν W R) (by simp [word,List.finRange_succ,Kind.pieces] :
      word L ε ![a,b,x] ![.single true,.single true,.double false] =
        [.spot true a,.spot true b,.pole false x])).trans (mean_triple h hij R _ _ _)
  rw [h4] at h5
  rw [mass,div_right_comm,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans h5

variable {q₀ b : Space} {κ δ : ℝ} {q : Fin n → Space}

theorem Stepped.wide (hq : Stepped q₀ b κ δ q) (h : Steps q₀ b κ δ) (hε : 0 < ε)
    (hε' : 8 * ε ≤ rung κ δ n) (hL : 4 * ‖b‖ + 3 * ε < L) : Wide L ε (0 :: b :: List.ofFn q) := by
  have hs := h.small
  have hb : 24 * κ ≤ ‖b‖ := by nlinarith [h.away,h.base,norm_nonneg b]
  have hle (k : Fin n) : ‖q k‖ ≤ 1 / 8 * ‖b‖ := (hq.end_le h k).trans (by gcongr)
  have hlo (k : Fin n) : 8 * ε ≤ ‖q k‖ := hε'.trans ((h.rung_anti k.isLt.le).trans (hq.low h k))
  have hbig : 8 * ε ≤ κ := by
    have h1 := h.rung_anti (Nat.zero_le n)
    have h2 : rung κ δ 0 = κ := by simp [rung]
    rw [h2] at h1
    linarith
  have hκ := h.top
  refine ⟨fun p hp => ?_,List.pairwise_cons.mpr ⟨fun p hp => ?_,List.pairwise_cons.mpr
    ⟨fun p hp => ?_,List.pairwise_ofFn.mpr fun k l hkl => hq.gap h hε hε' hkl.ne⟩⟩⟩
  · simp only [List.mem_cons,List.mem_ofFn] at hp
    rcases hp with rfl | rfl | ⟨k,rfl⟩
    · rw [norm_zero]
      linarith
    · linarith
    · linarith [hle k]
  · simp only [List.mem_cons,List.mem_ofFn] at hp
    rw [zero_sub,norm_neg]
    rcases hp with rfl | ⟨k,rfl⟩
    · linarith
    · linarith [hlo k]
  · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
    linarith [norm_sub_norm_le b (q k),hle k]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
