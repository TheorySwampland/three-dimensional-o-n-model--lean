module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Clock
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Matrix
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Martingale

/-! The energy of disjoint increments of a vector martingale between bounded
stopping times, used to count the pieces of slow/cap.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Schatten

open Table.Partition (size size_sq)

variable {W : Type} [Fintype W] {T : Schatten.Tree W} {H : ℕ} {α β : W → ℕ}
    {n : Type} [Fintype n] {M : ℕ → W → n → ℝ}

theorem Cut.mean (h : Cut T H α) (X : W → ℝ) :
    T.mean (fun ω => T.cond (α ω) X ω) = T.mean X := by
  rw [← T.mean_cond 0 _,← T.mean_cond 0 X]
  exact congrArg T.mean (funext fun ω => h.cond (Nat.zero_le (α ω)) X)

theorem Cut.mean_mul (h : Cut T H α) {X : W → ℝ}
    (hx : ∀ ω η, T.same (α ω) ω η → X η = X ω) (Y : W → ℝ) :
    T.mean (fun ω => X ω * T.cond (α ω) Y ω) = T.mean fun ω => X ω * Y ω := by
  rw [← h.mean (fun ω => X ω * Y ω)]
  refine congrArg T.mean (funext fun ω => ?_)
  have e : T.cond (α ω) (fun η => X η * Y η) ω =
      T.cond (α ω) (fun η => X ω * Y η) ω :=
    local_cond fun η hη => congrArg (· * Y η) (hx ω η hη)
  rw [e,Tree.cond_known_mul (Tree.known_const (X ω))]

/-- A finite vector process closed by its value at the endpoint. -/
def Closed (T : Schatten.Tree W) (H : ℕ) (M : ℕ → W → n → ℝ) : Prop :=
  ∀ i k, k ≤ H → ∀ ω, T.cond k (fun η => M H η i) ω = M k ω i

omit [Fintype n] in
theorem Closed.known (h : Closed T H M) (k : ℕ) (hk : k ≤ H) : T.Known k (M k) := by
  intro ω η he
  funext i
  rw [← h i k hk ω,← h i k hk η]
  exact T.known_cond _ _ _ _ he

omit [Fintype n] in
theorem Closed.cut_eq (h : Closed T H M) (hb : Cut T H β) (i : n) {k : ℕ} {ω : W}
    (hk : k ≤ β ω) : T.cond k (fun η => M (β η) η i) ω = M k ω i := by
  have he : (fun η => M (β η) η i) = fun η => T.cond (β η) (fun z => M H z i) η :=
    funext fun η => (h i _ (hb.le η) η).symm
  rw [he,hb.cond hk,h i _ (hk.trans (hb.le ω))]

omit [Fintype n] in
theorem Closed.square (h : Closed T H M) (ha : Cut T H α) (hb : Cut T H β)
    (he : ∀ ω, α ω ≤ β ω) (i : n) :
    T.mean (fun ω => (M (β ω) ω i - M (α ω) ω i)^2) =
      T.mean (fun ω => M (β ω) ω i ^ 2) - T.mean (fun ω => M (α ω) ω i ^ 2) := by
  let X (ω : W) := M (α ω) ω i
  let Y (ω : W) := M (β ω) ω i
  have hk (ω η) (hs : T.same (α ω) ω η) : X η = X ω := by
    unfold X
    rw [ha.agree _ ω η hs le_rfl,h.known _ (ha.le ω) ω η hs]
  have hy : T.mean (fun ω => X ω * Y ω) = T.mean (fun ω => X ω ^ 2) := by
    rw [← ha.mean_mul hk]
    refine congrArg T.mean (funext fun ω => ?_)
    rw [sq,h.cut_eq hb i (he ω)]
  have eq (ω) : (Y ω - X ω)^2 = Y ω^2 - 2*(X ω*Y ω) + X ω^2 := by ring
  change T.mean (fun ω => (Y ω - X ω)^2) = T.mean (fun ω => Y ω^2) - T.mean (fun ω => X ω^2)
  simp only [eq,T.mean_add,T.mean_sub,T.mean_mul,hy]
  ring

theorem Closed.energy (h : Closed T H M) (ha : Cut T H α) (hb : Cut T H β)
    (he : ∀ ω, α ω ≤ β ω) :
    T.mean (fun ω => size (fun i => M (β ω) ω i - M (α ω) ω i)^2) =
      T.mean (fun ω => size (M (β ω) ω)^2) - T.mean (fun ω => size (M (α ω) ω)^2) := by
  simp only [size_sq,T.mean_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => h.square ha hb he i

theorem Closed.le (h : Closed T H M) (ha : Cut T H α) :
    T.mean (fun ω => size (M (α ω) ω)^2) ≤ T.mean (fun ω => size (M H ω)^2) := by
  have hb : Cut T H (fun _ => H) := ⟨fun _ => le_rfl,fun _ _ _ _ _ => rfl⟩
  rw [← sub_nonneg,← h.energy ha hb ha.le]
  exact Tree.mean_nonneg fun ω => sq_nonneg _

/-- A nonnegative adapted cost whose mean on a random interval is the increment of
a bounded potential. -/
structure Energy (T : Schatten.Tree W) (H : ℕ) (C : ℝ) where
  price : ℕ → ℕ → W → ℝ
  known : ∀ j k, j ≤ k → k ≤ H → T.Known k (price j k)
  diag : ∀ j ω, price j j ω = 0
  pos : ∀ j k, j ≤ k → ∀ ω, 0 ≤ price j k ω
  potential : (W → ℕ) → ℝ
  lower : ∀ α, Cut T H α → 0 ≤ potential α
  upper : ∀ α, Cut T H α → potential α ≤ C
  step : ∀ α β, Cut T H α → Cut T H β → (∀ ω, α ω ≤ β ω) →
    T.mean (fun ω => price (α ω) (β ω) ω) = potential β - potential α

/-- The square of the displacement of one martingale is such a cost. -/
def Closed.displacement (h : Closed T H M) :
    Energy T H (T.mean (fun ω => size (M H ω)^2)) where
  price j k ω := size (fun i => M k ω i - M j ω i)^2
  known j k hj hk := fun ω η hs => by
    dsimp only
    rw [h.known _ hk ω η hs,h.known _ (hj.trans hk) ω η (T.anti hj hs)]
  diag := by simp [size_sq]
  pos _ _ _ _ := sq_nonneg _
  potential α := T.mean (fun ω => size (M (α ω) ω)^2)
  lower _ _ := Tree.mean_nonneg fun _ => sq_nonneg _
  upper _ := h.le
  step _ _ := h.energy

namespace Energy

variable {A B : ℝ}

def add (X : Energy T H A) (Y : Energy T H B) : Energy T H (A+B) where
  price j k ω := X.price j k ω + Y.price j k ω
  known j k h h' := (X.known j k h h').comp₂ (Y.known j k h h') (· + ·)
  diag j ω := by rw [X.diag,Y.diag,add_zero]
  pos j k h ω := add_nonneg (X.pos j k h ω) (Y.pos j k h ω)
  potential α := X.potential α + Y.potential α
  lower α h := add_nonneg (X.lower α h) (Y.lower α h)
  upper α h := add_le_add (X.upper α h) (Y.upper α h)
  step α β ha hb he := by
    rw [T.mean_add,X.step _ _ ha hb he,Y.step _ _ ha hb he]
    ring

def sum {ι : Type} (s : Finset ι) {a : ι → ℝ} (X : ∀ i, Energy T H (a i)) :
    Energy T H (∑ i ∈ s, a i) where
  price j k ω := ∑ i ∈ s, (X i).price j k ω
  known j k h h' := Tree.Known.sum s fun i _ => (X i).known j k h h'
  diag j ω := sum_eq_zero fun i _ => (X i).diag j ω
  pos j k h ω := sum_nonneg fun i _ => (X i).pos j k h ω
  potential α := ∑ i ∈ s, (X i).potential α
  lower α h := sum_nonneg fun i _ => (X i).lower α h
  upper α h := sum_le_sum fun i _ => (X i).upper α h
  step α β ha hb he := by
    rw [T.mean_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (X i).step _ _ ha hb he

open scoped Classical in
/-- A single unit is charged at the first failure of an adapted condition. -/
def gate (ok : ℕ → W → Prop) (known : ∀ k, T.Known k (ok k))
    (anti : ∀ j k, j ≤ k → ∀ ω, ok k ω → ok j ω) (H : ℕ) : Energy T H 1 where
  price j k ω := (if ok k ω then 0 else 1) - (if ok j ω then 0 else 1)
  known j k hj _ := fun ω η hs => by
    dsimp only
    simp only [known k ω η hs,known j ω η (T.anti hj hs)]
  diag _ _ := sub_self _
  pos j k h ω := by
    by_cases hk : ok k ω
    · simp [hk,anti j k h ω hk]
    simp only [ite_eq_right hk]
    split_ifs <;> norm_num
  potential α := T.mean fun ω => if ok (α ω) ω then 0 else 1
  lower _ _ := Tree.mean_nonneg fun _ => by split_ifs <;> norm_num
  upper α _ := (Tree.mean_mono (T := T) (Y := fun _ => 1) (fun _ => by split_ifs <;> norm_num)).trans_eq
    (T.mean_const 1)
  step _ _ _ _ _ := T.mean_sub _ _

end Energy

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
