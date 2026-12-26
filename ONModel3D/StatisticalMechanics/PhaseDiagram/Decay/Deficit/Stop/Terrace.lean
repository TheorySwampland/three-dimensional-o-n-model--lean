module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Terminal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Halt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Group
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Shelf

/-! The rows of one group on its segment up to the common stop, as a stretch of the far estimate,
positive/controller.md, the section on the rows which end at their order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

/-- The input for one group of rows: the stopped tables, the bounds of the group on its segment, the
bounds of the columns and of the rectangle, and the division of the drift. -/
structure Terrace {Ω : Type} [Fintype Ω] (T : Tree Ω) (K : ℕ) (n X Y : Type) [Fintype n] [DecidableEq n]
    [Fintype Y] [DecidableEq Y] (ζ C₀ β : ℝ) (i₀ : ℕ) where
  e : n → ℕ
  row : n → ℝ
  col : n → ℝ
  p : n → X
  ε : ℕ → Ω → ℝ
  G : ℕ → Ω → X → X → ℝ
  H : ℕ → Ω → X → X → ℝ
  F : ℕ → Ω → X → X → ℝ
  Λ : ℕ → Ω → X → X → ℝ
  act : ℕ → Ω → Prop
  start : ℕ
  stop : ℕ
  lay : Matrix Y n ℝ
  group : (X → X → ℝ) → Matrix Y Y ℝ
  column : Ω → Matrix n n ℝ
  rough : Ω → ℝ
  drift : Ω → ℝ
  jump : Ω → ℝ
  is_noise : Row.Noise T K ε
  kernel : ∀ k ω, Kernel (G k ω)
  loss : ∀ k ω, Kernel (Λ k ω)
  G_known : ∀ k ≤ K, T.Known k (G k)
  H_known : ∀ k < K, T.Known k (H k)
  Λ_known : ∀ k < K, T.Known (k+1) (Λ k)
  act_known : ∀ k ≤ K, T.Known k (act k)
  step : ∀ k < K, ∀ ω x y, G (k+1) ω x y - G k ω x y = ε k ω * H k ω x y + F k ω x y - Λ k ω x y
  lay_le : top lay ≤ 1
  group_pos : ∀ D, Kernel D → (group D).PosSemidef
  alive : ∀ a, row a ≠ 0 → stop < e a
  frozen_eq : ∀ k ≤ stop, ∀ ω, frozen e row p (fun k => G k ω) k = layᵀ * group (G k ω) * lay
  lift_eq : ∀ k ≤ stop, ∀ ω, lift e row p k (Λ k ω) = layᵀ * group (Λ k ω) * lay
  stop_le : stop < K
  shelter : ∀ k ω, live act k ω → (∃ U : Matrix Y Y ℝ, U.PosSemidef ∧ norm (7/2) U ≤ β ∧
      ∀ l ≤ k, start ≤ l → l ≤ stop → Below (group (G l ω)) U) ∧
    ∀ I : Finset ℕ, (∀ l ∈ I, l < k ∧ start ≤ l ∧ l ≤ stop) → norm (7/2) (∑ l ∈ I, group (Λ l ω)) ≤ β
  column_pos : ∀ ω, (column ω).PosSemidef
  column_le : ∀ s ≤ K, ∀ ω, Below (cut e s (frozen e col p (fun k => halted act G k ω) s)) (column ω)
  rough_le : ∀ ω, Rough K (cross e row col p fun k => halted act G k ω) (rough ω)
  jump_nonneg : ∀ ω, 0 ≤ jump ω
  jump_le : ∀ k < K, ∀ ω, live act k ω → Row.total (raise e row col p k (H k ω)) ≤ jump ω
  segments : ∀ t > 0, ∀ i ≥ i₀, ∃ (q : ℕ) (f : ℕ → Ω → Fin q),
    (q:ℝ) ≤ C₀ * (2^i)^(1/10000:ℝ) ∧ (∀ j < K, T.Known j (f j)) ∧
    (∀ ω, Row.Fibered fun j => f j ω) ∧ ∀ ω, drift ω ^ 2 ≤ t → ∃ c : Fin q → ℝ,
      (∀ b, Row.Splits K (fun j => raise e row col p j (F j ω))
        (fun j => j < K ∧ live act j ω ∧ live act (j+1) ω ∧ f j ω = b ∧ f (j+1) ω = b) (c b)) ∧
      ∑ b, c b ^ 2 ≤ (2^i)^(-2*ζ) * t

namespace Terrace

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X Y : Type} [Fintype n] [DecidableEq n]
  [Fintype Y] [DecidableEq Y] {ζ C₀ β : ℝ} {i₀ : ℕ} (S : Terrace T K n X Y ζ C₀ β i₀)

/-- The steps of the segment before the common stop. -/
def on (k : ℕ) (ω : Ω) : Prop := live S.act k ω ∧ S.start ≤ k ∧ k ≤ S.stop

theorem on_known {k : ℕ} (hk : k ≤ K) : T.Known k (S.on k) := fun ω ω' h => by
  have h₁ : live S.act k ω = live S.act k ω' :=
    live_known (fun j hj => S.act_known j (hj.trans hk)) ω ω' h
  simp only [on,h₁]

/-- One matrix above all rows of the segment before the stop. -/
theorem exists_upper (hβ : 0 ≤ β) (ω : Ω) : ∃ U : Matrix n n ℝ, U.PosSemidef ∧ norm (7/2) U ≤ β ∧
    (∀ k, S.on k ω → Below (frozen S.e S.row S.p (fun k => S.G k ω) k) U) ∧
    ∀ I : Finset ℕ, (∀ l ∈ I, S.on l ω ∧ S.on (l+1) ω) →
      norm (7/2) (∑ l ∈ I, lift S.e S.row S.p l (S.Λ l ω)) ≤ β := by
  classical
  let A : Finset ℕ := {k ∈ range (S.stop+1) | S.on k ω}
  by_cases h : A.Nonempty
  · have h₁ := A.max'_mem h
    set m := A.max' h
    have hm := (mem_filter.mp h₁).2
    have hmax (k : ℕ) (hk : S.on k ω) : k ≤ m :=
      A.le_max' k (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk.2.2),hk⟩)
    obtain ⟨⟨U,hU,hU',hU''⟩,hL⟩ := S.shelter m ω hm.1
    refine ⟨S.layᵀ * U * S.lay,hU.conjTranspose_mul_mul_same S.lay,
      (norm_sandwich_le (by norm_num) S.lay_le U).trans hU',fun k hk => ?_,fun I hI => ?_⟩
    · rw [S.frozen_eq k hk.2.2 ω,Below,← Matrix.sub_mul,← Matrix.mul_sub]
      exact Matrix.PosSemidef.conjTranspose_mul_mul_same (hU'' k (hmax k hk) hk.2.1 hk.2.2) S.lay
    · have h₂ : ∑ l ∈ I, lift S.e S.row S.p l (S.Λ l ω) =
          S.layᵀ * (∑ l ∈ I, S.group (S.Λ l ω)) * S.lay := by
        rw [Matrix.mul_sum,Matrix.sum_mul]
        exact sum_congr rfl fun l hl => S.lift_eq l (hI l hl).1.2.2 ω
      rw [h₂]
      refine (norm_sandwich_le (by norm_num) S.lay_le _).trans (hL I fun l hl => ?_)
      exact ⟨hmax (l+1) (hI l hl).2,(hI l hl).1.2.1,(hI l hl).1.2.2⟩
  · have h₁ (k : ℕ) : ¬ S.on k ω := fun hk =>
      h ⟨k,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk.2.2),hk⟩⟩
    refine ⟨0,PosSemidef.zero,by rwa [norm_zero (by norm_num)],fun k hk => absurd hk (h₁ k),fun I hI => ?_⟩
    have h₂ : I = ∅ := eq_empty_of_forall_notMem fun l hl => h₁ l (hI l hl).1
    rwa [h₂,sum_empty,norm_zero (by norm_num)]

theorem halted_on {k : ℕ} {ω : Ω} (h : S.on k ω) (c : n → ℝ) :
    frozen S.e c S.p (fun k => halted S.act S.G k ω) k = frozen S.e c S.p (fun k => S.G k ω) k := by
  ext a b
  have h₁ : halted S.act S.G (min k (min (S.e a) (S.e b))) ω = S.G (min k (min (S.e a) (S.e b))) ω := by
    rw [halted,clock_live (live_anti (min_le_left _ _) h.1)]
  simp only [frozen,of_apply,h₁]

/-- The group as a stretch of the far estimate. -/
def span (hβ : 0 ≤ β) : Span T K n X ζ C₀ β i₀ where
  e := S.e
  row := S.row
  col := S.col
  p := S.p
  ε := S.ε
  G := halted S.act S.G
  H := held (live S.act) S.H
  F := held (live S.act) S.F
  Λ := held (live S.act) S.Λ
  on := S.on
  upper := fun ω => (S.exists_upper hβ ω).choose
  column := S.column
  rough := S.rough
  drift := S.drift
  jump := S.jump
  is_noise := S.is_noise
  kernel := fun k ω => S.kernel _ ω
  loss := held_kernel fun k ω _ => S.loss k ω
  G_known := fun k hk => halted_known (fun j hj => S.G_known j (hj.trans hk))
    fun j hj => S.act_known j (hj.le.trans hk)
  H_known := fun k hk => held_known (live_known fun j hj => S.act_known j (hj.trans hk.le)) (S.H_known k hk)
  Λ_known := fun k hk => fun ω ω' h => by
    have h₁ : live S.act k ω = live S.act k ω' :=
      live_known (fun j hj => S.act_known j (hj.trans hk.le)) ω ω' (T.anti k.le_succ h)
    by_cases h₂ : live S.act k ω
    · rw [held_on h₂,held_on (h₁ ▸ h₂),S.Λ_known k hk ω ω' h]
    · rw [held_off h₂,held_off (h₁ ▸ h₂)]
  step := halted_step S.step
  on_known := fun j hj => S.on_known hj
  on_convex := fun ω i j k hij hjk hi hk =>
    ⟨live_anti hjk hk.1,hi.2.1.trans hij,hjk.trans hk.2.2⟩
  alive := fun j ω h a ha => (h.2.2.trans_lt (S.alive a ha)).le
  upper_pos := fun ω => (S.exists_upper hβ ω).choose_spec.1
  upper_le := fun j ω h => by
    rw [S.halted_on h]
    exact (S.exists_upper hβ ω).choose_spec.2.2.1 j h
  upper_norm := fun ω => (S.exists_upper hβ ω).choose_spec.2.1
  column_pos := S.column_pos
  column_le := S.column_le
  rough_le := S.rough_le
  jump_nonneg := S.jump_nonneg
  jump_le := fun j hj ω h => by
    rw [held_on h.1]
    exact S.jump_le j hj ω h.1
  segments := fun t ht i hi => by
    obtain ⟨q,f,h₁,h₂,h₃,h₄⟩ := S.segments t ht i hi
    refine ⟨q,f,h₁,h₂,h₃,fun ω hω => ?_⟩
    obtain ⟨c,h₅,h₆⟩ := h₄ ω hω
    refine ⟨c,fun b => (h₅ b).congr fun j hj => ⟨⟨hj.1,hj.2.1.1,hj.2.2.1.1,hj.2.2.2⟩,?_⟩,h₆⟩
    rw [held_on hj.2.1.1]

/-- The losses of the rows of the group on the inner steps. -/
theorem lost_row_le (hβ : 0 ≤ β) (ω : Ω) : norm (7/2) ((S.span hβ).lost S.row ω) ≤ β := by
  classical
  have h₁ : (S.span hβ).lost S.row ω = ∑ l ∈ range K with S.on l ω ∧ S.on (l+1) ω,
      lift S.e S.row S.p l (S.Λ l ω) := by
    rw [Span.lost,sum_filter]
    refine sum_congr rfl fun k _ => ?_
    change inner S.on (fun k ω => lift S.e S.row S.p k (held (live S.act) S.Λ k ω)) k ω = _
    by_cases h : S.on k ω ∧ S.on (k+1) ω
    · rw [inner_on h.1 h.2,ite_eq_left h,held_on h.1.1]
    · rw [inner_off h,ite_eq_right h]
  rw [h₁]
  exact (S.exists_upper hβ ω).choose_spec.2.2.2 _ fun l hl => (mem_filter.mp hl).2

end Terrace

/-- A segment carrying a bound on the tested increments, onset/jump.md (1).
Only steps inside this segment and before the common stop are tested. -/
structure JumpTerrace {Ω : Type} [Fintype Ω] (T : Tree Ω) (K : ℕ) (n X Y : Type) [Fintype n] [DecidableEq n]
    [Fintype Y] [DecidableEq Y] (ζ C₀ β : ℝ) (i₀ : ℕ) where
  e : n → ℕ
  row : n → ℝ
  col : n → ℝ
  p : n → X
  ε : ℕ → Ω → ℝ
  G : ℕ → Ω → X → X → ℝ
  H : ℕ → Ω → X → X → ℝ
  F : ℕ → Ω → X → X → ℝ
  Λ : ℕ → Ω → X → X → ℝ
  act : ℕ → Ω → Prop
  start : ℕ
  stop : ℕ
  lay : Matrix Y n ℝ
  group : (X → X → ℝ) → Matrix Y Y ℝ
  column : Ω → Matrix n n ℝ
  rough : Ω → ℝ
  drift : Ω → ℝ
  jump : Ω → ℝ
  is_noise : Row.Noise T K ε
  kernel : ∀ k ω, Kernel (G k ω)
  loss : ∀ k ω, Kernel (Λ k ω)
  G_known : ∀ k ≤ K, T.Known k (G k)
  H_known : ∀ k < K, T.Known k (H k)
  Λ_known : ∀ k < K, T.Known (k+1) (Λ k)
  act_known : ∀ k ≤ K, T.Known k (act k)
  step : ∀ k < K, ∀ ω x y, G (k+1) ω x y - G k ω x y = ε k ω * H k ω x y + F k ω x y - Λ k ω x y
  lay_le : top lay ≤ 1
  group_pos : ∀ D, Kernel D → (group D).PosSemidef
  alive : ∀ a, row a ≠ 0 → stop < e a
  frozen_eq : ∀ k ≤ stop, ∀ ω, frozen e row p (fun k => G k ω) k = layᵀ * group (G k ω) * lay
  lift_eq : ∀ k ≤ stop, ∀ ω, lift e row p k (Λ k ω) = layᵀ * group (Λ k ω) * lay
  stop_le : stop < K
  shelter : ∀ k ω, live act k ω → (∃ U : Matrix Y Y ℝ, U.PosSemidef ∧ norm (7/2) U ≤ β ∧
      ∀ l ≤ k, start ≤ l → l ≤ stop → Below (group (G l ω)) U) ∧
    ∀ I : Finset ℕ, (∀ l ∈ I, l < k ∧ start ≤ l ∧ l ≤ stop) → norm (7/2) (∑ l ∈ I, group (Λ l ω)) ≤ β
  column_pos : ∀ ω, (column ω).PosSemidef
  column_le : ∀ s ≤ K, ∀ ω, Below (cut e s (frozen e col p (fun k => halted act G k ω) s)) (column ω)
  rough_le : ∀ ω, Rough K (cross e row col p fun k => halted act G k ω) (rough ω)
  jump_nonneg : ∀ ω, 0 ≤ jump ω
  jump_le : ∀ k < K, ∀ ω, live act k ω → start ≤ k → k ≤ stop →
    Row.Jump (raise e row col p k (H k ω)) (jump ω)
  segments : ∀ t > 0, ∀ i ≥ i₀, ∃ (q : ℕ) (f : ℕ → Ω → Fin q),
    (q:ℝ) ≤ C₀ * (2^i)^(1/10000:ℝ) ∧ (∀ j < K, T.Known j (f j)) ∧
    (∀ ω, Row.Fibered fun j => f j ω) ∧ ∀ ω, drift ω ^ 2 ≤ t → ∃ c : Fin q → ℝ,
      (∀ b, Row.Splits K (fun j => raise e row col p j (F j ω))
        (fun j => j < K ∧ live act j ω ∧ live act (j+1) ω ∧ f j ω = b ∧ f (j+1) ω = b) (c b)) ∧
      ∑ b, c b ^ 2 ≤ (2^i)^(-2*ζ) * t

namespace JumpTerrace

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X Y : Type} [Fintype n] [DecidableEq n]
  [Fintype Y] [DecidableEq Y] {ζ C₀ β : ℝ} {i₀ : ℕ} (S : JumpTerrace T K n X Y ζ C₀ β i₀)

/-- The steps of the segment before the common stop. -/
def on (k : ℕ) (ω : Ω) : Prop := live S.act k ω ∧ S.start ≤ k ∧ k ≤ S.stop

/-- The same stopped tables, using their finite sum to fill the unrestricted bound in
`Terrace`. The cost in `charge` and the moment estimate uses only `S.jump`. -/
def terrace : Terrace T K n X Y ζ C₀ β i₀ :=
  { S with
    jump := fun ω => ∑ k ∈ range K, Row.total (raise S.e S.row S.col S.p k (S.H k ω))
    jump_nonneg := fun _ => sum_nonneg fun _ _ => Row.total_nonneg _
    jump_le := fun _ hk ω _ => single_le_sum
      (fun j _ => Row.total_nonneg (raise S.e S.row S.col S.p j (S.H j ω))) (mem_range.mpr hk) }

theorem on_known {k : ℕ} (hk : k ≤ K) : T.Known k (S.on k) := S.terrace.on_known hk

theorem charge (hβ : 0 ≤ β) : (S.terrace.span hβ).system.Charge S.jump := by
  refine (S.terrace.span hβ).charge S.jump_nonneg fun j hj ω h => ?_
  change live S.act j ω ∧ S.start ≤ j ∧ j ≤ S.stop at h
  change Row.Jump (raise S.e S.row S.col S.p j (held (live S.act) S.H j ω)) (S.jump ω)
  rw [held_on h.1]
  exact S.jump_le j hj ω h.1 h.2.1 h.2.2

end JumpTerrace

/-- The full Hilbert–Schmidt bound supplies the tested bound on every segment. -/
def Terrace.tested {Ω : Type} [Fintype Ω] {T : Tree Ω} {K : ℕ} {n X Y : Type} [Fintype n]
    [DecidableEq n] [Fintype Y] [DecidableEq Y] {ζ C₀ β : ℝ} {i₀ : ℕ}
    (S : Terrace T K n X Y ζ C₀ β i₀) : JumpTerrace T K n X Y ζ C₀ β i₀ :=
  { S with jump_le := fun j hj ω h _ _ => Row.jump_of_total (S.jump_le j hj ω h) }

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
