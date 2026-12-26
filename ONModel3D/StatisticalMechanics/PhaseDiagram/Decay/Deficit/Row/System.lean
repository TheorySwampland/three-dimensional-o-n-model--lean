module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Level
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Noise

/-! The discrete setting of slow/far.md (1) to (3) on a finite tree, with binary noise, and
its restriction to the times after a stopping time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset

variable {Ω : Type} [Fintype Ω]


/-- A matrix valued process with noise, two finite variations and its pointwise bounds. The base
is `2 ^ i₀`, the upper bound of the rows is `c₀`, and the number of the segments is at most
`C₀ m ^ (1/10000)` for the scale `m`. -/
structure System (T : Schatten.Tree Ω) (K : ℕ) (R C : Type) [Fintype R] [Fintype C] [DecidableEq R]
    [DecidableEq C] (ζ C₀ c₀ : ℝ) (i₀ : ℕ) where
  N : ℕ → Ω → Matrix R C ℝ
  M : ℕ → Ω → Matrix R C ℝ
  F : ℕ → Ω → Matrix R C ℝ
  D : ℕ → Ω → Matrix R C ℝ
  A : ℕ → Ω → Matrix R R ℝ
  noise : ℕ → Ω → ℝ
  finish : C → ℕ
  upper : Ω → Matrix R R ℝ
  rough : Ω → Matrix R R ℝ
  column : Ω → Matrix C C ℝ
  /-- The cost of the deduction, `d` in the source. -/
  deduct : Ω → ℝ
  /-- The cost of the local variation, `f` in the source. -/
  drift : Ω → ℝ
  /-- The largest square sum of one step. -/
  jump : Ω → ℝ
  is_noise : Noise T K noise
  N_known : ∀ j < K, T.Known j (N j)
  A_known : ∀ j < K, T.Known j (A j)
  D_known : ∀ j < K, T.Known (j+1) (D j)
  step : ∀ j < K, ∀ ω, M (j+1) ω - M j ω = noise j ω • N j ω + F j ω + D j ω
  dead : ∀ j < K, ∀ ω ρ c, finish c ≤ j → N j ω ρ c = 0
  symm : ∀ j ω, (A j ω)ᵀ = A j ω
  dom : ∀ j ≤ K, ∀ ω y x, (∀ c, finish c < j → x c = 0) →
    (y ⬝ᵥ M j ω *ᵥ x)^2 ≤ (y ⬝ᵥ A j ω *ᵥ y) * (x ⬝ᵥ column ω *ᵥ x)
  column_pos : ∀ ω x, 0 ≤ x ⬝ᵥ column ω *ᵥ x
  upper_le : ∀ j ≤ K, ∀ ω y, y ⬝ᵥ A j ω *ᵥ y ≤ y ⬝ᵥ upper ω *ᵥ y
  upper_norm : ∀ ω, Schatten.norm (7/2) (upper ω) ≤ c₀
  rough_le : ∀ j ≤ K, ∀ ω y, ∑ c, ((M j ω)ᵀ *ᵥ y) c ^ 2 ≤ y ⬝ᵥ rough ω *ᵥ y
  deduct_nonneg : ∀ ω, 0 ≤ deduct ω
  factors : ∀ ω, Factors K (fun j => D j ω) (fun j => j < K) (deduct ω)
  jump_nonneg : ∀ ω, 0 ≤ jump ω
  jump_le : ∀ j < K, ∀ ω, total (N j ω) ≤ jump ω
  segments : ∀ t > 0, ∀ i ≥ i₀, ∃ (q : ℕ) (f : ℕ → Ω → Fin q),
    (q:ℝ) ≤ C₀ * (2^i)^(1/10000:ℝ) ∧ (∀ j < K, T.Known j (f j)) ∧
    (∀ ω, Fibered fun j => f j ω) ∧ ∀ ω, drift ω ^ 2 ≤ t → ∃ c : Fin q → ℝ,
      (∀ b, Splits K (fun j => F j ω)
        (fun j => j < K ∧ f j ω = b ∧ ¬ Stop (fun j => f j ω) j) (c b)) ∧
      ∑ b, c b ^ 2 ≤ (2^i)^(-2*ζ) * t

/-- The square sum of a sum of squares grows with the set of times. -/
theorem total_sum_mono {ι R C : Type} [Fintype R] [Fintype C] {s t : Finset ι} (hst : s ⊆ t)
    (N : ι → Matrix R C ℝ) : total (∑ j ∈ s, (N j)ᵀ * N j) ≤ total (∑ j ∈ t, (N j)ᵀ * N j) := by
  have h1 (s : Finset ι) : total (∑ j ∈ s, (N j)ᵀ * N j) =
      ∑ i ∈ s, ∑ j ∈ s, total (N i * (N j)ᵀ) := by
    have h2 (i j : ι) : total (N i * (N j)ᵀ) =
        ∑ a, ∑ b, ((N i)ᵀ * N i) a b * ((N j)ᵀ * N j) a b := by
      have h3 : total (N i * (N j)ᵀ) = trace ((N i * (N j)ᵀ)ᵀ * (N i * (N j)ᵀ)) := by
        rw [← total_transpose, total, trace]
        refine sum_congr rfl fun a _ => ?_
        rw [diag_apply, Matrix.mul_apply]
        exact sum_congr rfl fun i _ => by rw [transpose_apply, sq]
      have h4 : N j * ((N i)ᵀ * N i * (N j)ᵀ) = N j * ((N i)ᵀ * N i) * (N j)ᵀ := by
        simp only [Matrix.mul_assoc]
      rw [h3, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (N i)ᵀ, h4,
        trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm, trace]
      refine sum_congr rfl fun a _ => ?_
      rw [diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun b _ => ?_
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact sum_congr rfl fun ρ _ => mul_comm _ _
    simp only [h2]
    simp only [total, Matrix.sum_apply, sq, sum_mul_sum]
    simp only [sum_comm (s := s) (t := (univ : Finset C))]
  rw [h1, h1]
  refine (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hst
    fun j _ _ => total_nonneg _).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hst fun i _ _ => sum_nonneg fun j _ => total_nonneg _

variable {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C] [DecidableEq R]
  [DecidableEq C] {ζ C₀ c₀ d : ℝ} {i₀ : ℕ}

namespace System

variable (S : System T K R C ζ C₀ c₀ i₀)

/-- The square function on the side of the columns. -/
def square (ω : Ω) : Matrix C C ℝ := gram (fun j => S.N j ω) K

/-- The square function on the side of the rows. -/
def rowSquare (ω : Ω) : Matrix R R ℝ := ∑ j ∈ range K, S.N j ω * (S.N j ω)ᵀ

/-- A single pathwise cost for the tested increments. No measurability condition is needed. -/
structure Charge (S : System T K R C ζ C₀ c₀ i₀) (x : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ x ω
  bound : ∀ j < K, ∀ ω, Jump (S.N j ω) (x ω)

theorem charge : S.Charge S.jump :=
  ⟨S.jump_nonneg, fun j hj ω => jump_of_total (S.jump_le j hj ω)⟩

/-- The right side of slow/far.md (4) with the tested cost of onset/jump.md (1). -/
def costWith (x : Ω → ℝ) (ω : Ω) : ℝ := √(total (S.square ω)) + √(total (S.rowSquare ω)) +
  √(total (S.rough ω)) + (2^i₀)^2 * c₀ * Schatten.norm 4 (S.column ω) + S.deduct ω ^ 2 +
    S.drift ω ^ 2 + (2^i₀)^2 * x ω

/-- The right side of slow/far.md (4), with the additional term of the largest step. -/
def cost (ω : Ω) : ℝ := S.costWith S.jump ω

open scoped Classical in
/-- The noise coefficients from the time `σ` on. -/
def later (σ : Ω → ℕ) (j : ℕ) (ω : Ω) : Matrix R C ℝ := if σ ω ≤ j ∧ j < K then S.N j ω else 0

theorem later_eq {σ : Ω → ℕ} {j : ℕ} {ω : Ω} (h : σ ω ≤ j) (hj : j < K) :
    S.later σ j ω = S.N j ω := ite_eq_left ⟨h,hj⟩

theorem later_zero {σ : Ω → ℕ} {j : ℕ} {ω : Ω} (h : j < σ ω ∨ K ≤ j) : S.later σ j ω = 0 :=
  ite_eq_right fun h' => by omega

theorem later_cases (σ : Ω → ℕ) (j : ℕ) (ω : Ω) :
    S.later σ j ω = S.N j ω ∧ j < K ∨ S.later σ j ω = 0 := by
  by_cases h : σ ω ≤ j ∧ j < K
  · exact .inl ⟨ite_eq_left h, h.2⟩
  · exact .inr (ite_eq_right h)

theorem later_known {σ : Ω → ℕ} (hσ : ∀ j < K, T.Known j (fun ω => σ ω ≤ j)) {j : ℕ} (hj : j < K) :
    T.Known j (S.later σ j) := fun ω ω' h => by
  have h1 : (σ ω ≤ j) = (σ ω' ≤ j) := hσ j hj ω ω' h
  rw [later, later]
  simp only [h1, S.N_known j hj ω ω' h]

theorem later_square (σ : Ω → ℕ) (ω : Ω) :
    total (gram (fun j => S.later σ j ω) K) ≤ total (S.square ω) := by
  classical
  have h1 : gram (fun j => S.later σ j ω) K = ∑ j ∈ range K with σ ω ≤ j, (S.N j ω)ᵀ * S.N j ω := by
    rw [gram, sum_filter]
    refine sum_congr rfl fun j hj => ?_
    split_ifs with h
    · rw [S.later_eq h (mem_range.mp hj)]
    · rw [S.later_zero (.inl (not_le.mp h)), Matrix.mul_zero]
  rw [h1]
  exact total_sum_mono (filter_subset _ _) fun j => S.N j ω

theorem later_rowSquare (σ : Ω → ℕ) (ω : Ω) :
    total (∑ j ∈ range K, S.later σ j ω * (S.later σ j ω)ᵀ) ≤ total (S.rowSquare ω) := by
  classical
  have h1 : ∑ j ∈ range K, S.later σ j ω * (S.later σ j ω)ᵀ =
      ∑ j ∈ range K with σ ω ≤ j, ((S.N j ω)ᵀ)ᵀ * (S.N j ω)ᵀ := by
    rw [sum_filter]
    refine sum_congr rfl fun j hj => ?_
    split_ifs with h
    · rw [S.later_eq h (mem_range.mp hj), transpose_transpose]
    · rw [S.later_zero (.inl (not_le.mp h)), Matrix.zero_mul]
  rw [h1]
  refine (total_sum_mono (filter_subset _ _) fun j => (S.N j ω)ᵀ).trans (le_of_eq ?_)
  simp only [transpose_transpose]; rfl

variable {x : Ω → ℝ}

theorem cost_bounds_of_charge (hx : S.Charge x) (hc : 0 < c₀) {ω : Ω} (hd : 0 < d) (h : S.costWith x ω ≤ d) :
    total (S.square ω) ≤ d^2 ∧ total (S.rowSquare ω) ≤ d^2 ∧ total (S.rough ω) ≤ d^2 ∧
      Schatten.norm 4 (S.column ω) ≤ d * ((2^i₀)^2)⁻¹ / c₀ ∧ S.deduct ω ≤ √d ∧
        S.drift ω ^ 2 ≤ d ∧ x ω ≤ d * ((2^i₀)^2)⁻¹ := by
  have h1 := Real.sqrt_nonneg (total (S.square ω))
  have h2 := Real.sqrt_nonneg (total (S.rowSquare ω))
  have h3 := Real.sqrt_nonneg (total (S.rough ω))
  have hp : (0:ℝ) < (2^i₀)^2 := by positivity
  have h4 : 0 ≤ (2^i₀)^2 * c₀ * Schatten.norm 4 (S.column ω) :=
    mul_nonneg (by positivity) (Schatten.norm_nonneg _ _)
  have h5 := sq_nonneg (S.deduct ω)
  have h6 := sq_nonneg (S.drift ω)
  have h7 : 0 ≤ (2^i₀)^2 * x ω := mul_nonneg hp.le (hx.nonneg ω)
  rw [costWith] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, by linarith, ?_⟩
  · exact (Real.sqrt_le_left hd.le).mp (by linarith)
  · exact (Real.sqrt_le_left hd.le).mp (by linarith)
  · exact (Real.sqrt_le_left hd.le).mp (by linarith)
  · rw [le_div_iff₀ hc, ← div_eq_mul_inv, le_div_iff₀ hp]
    linarith
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [← div_eq_mul_inv, le_div_iff₀ hp]
    linarith

theorem cost_bounds (hc : 0 < c₀) {ω : Ω} (hd : 0 < d) (h : S.cost ω ≤ d) :
    total (S.square ω) ≤ d^2 ∧ total (S.rowSquare ω) ≤ d^2 ∧ total (S.rough ω) ≤ d^2 ∧
      Schatten.norm 4 (S.column ω) ≤ d * ((2^i₀)^2)⁻¹ / c₀ ∧ S.deduct ω ≤ √d ∧
        S.drift ω ^ 2 ≤ d ∧ S.jump ω ≤ d * ((2^i₀)^2)⁻¹ :=
  S.cost_bounds_of_charge S.charge hc hd h

/-- One path below the height `d`. -/
theorem path_of_charge (hx : S.Charge x) (hc : 0 < c₀) (hd : 0 < d) {m κ μ : ℝ} (hm : m^(-2*μ) = ((2^i₀)^2)⁻¹)
    (σ : Ω → ℕ) {ω : Ω} (h : S.costWith x ω ≤ d) {q : ℕ} {f : ℕ → Ω → Fin q}
    (hq : (q:ℝ) ≤ C₀ * m^(1/10000:ℝ)) (hf : Fibered fun j => f j ω)
    (hF : S.drift ω ^ 2 ≤ d → ∃ c : Fin q → ℝ, (∀ b, Splits K (fun j => S.F j ω)
      (fun j => j < K ∧ f j ω = b ∧ ¬ Stop (fun j => f j ω) j) (c b)) ∧
        ∑ b, c b ^ 2 ≤ m^(-2*ζ) * d) :
    JumpPath ζ C₀ m κ μ d c₀ (σ ω) K q (fun j => S.later σ j ω) (fun j => S.M j ω) (fun j => S.F j ω)
      (fun j => S.D j ω) (fun j => S.A j ω) (fun j => S.noise j ω) S.finish (fun j => f j ω)
      (S.jump ω) (x ω) (S.upper ω) (S.rough ω) (S.column ω) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := S.cost_bounds_of_charge hx hc hd h
  exact {
    rows := {
      step := fun j hj hj' => by
        simp only [S.later_eq hj hj']; exact S.step j hj' ω
      dead := fun j ρ c hc => by
        obtain ⟨h8,hj⟩ | h8 := S.later_cases σ j ω
        · simp only [h8]; exact S.dead j hj ω ρ c hc
        · simp only [h8]; rfl
      symm := fun j => S.symm j ω
      dom := fun j hj y x hx => S.dom j hj ω y x hx
      pos := S.column_pos ω
      rough := fun j hj y => S.rough_le j hj ω y
      noise := fun j hj => S.is_noise.upper j hj ω
      small := fun j hj => by
        obtain ⟨h8,-⟩ | h8 := S.later_cases σ j ω
        · simp only [h8]; exact S.jump_le j hj ω
        · simp only [h8]
          simpa [total] using S.jump_nonneg ω }
    jump_le := fun j hj => by
      obtain ⟨h8,-⟩ | h8 := S.later_cases σ j ω
      · rw [h8]; exact hx.bound j hj ω
      · rw [h8]; exact Jump.zero (hx.nonneg ω)
    outside := fun j hj => S.later_zero hj
    upper := fun j hj y => S.upper_le j hj ω y
    upper_norm := S.upper_norm ω
    column_norm := by rw [hm]; exact h4
    rough_norm := h3
    gram_norm := (S.later_square σ ω).trans h1
    row_norm := (S.later_rowSquare σ ω).trans h2
    step_nonneg := hx.nonneg ω
    step_le := by rw [hm]; exact h7
    factors := by
      obtain ⟨T',i,time,U,V,k1,k2,k3⟩ := S.factors ω
      exact ⟨T',i,time,U,V,k1,k2,k3.trans h5⟩
    card := hq
    fibered := hf
    splits := hF h6 }

theorem path (hc : 0 < c₀) (hd : 0 < d) {m κ μ : ℝ} (hm : m^(-2*μ) = ((2^i₀)^2)⁻¹)
    (σ : Ω → ℕ) {ω : Ω} (h : S.cost ω ≤ d) {q : ℕ} {f : ℕ → Ω → Fin q}
    (hq : (q:ℝ) ≤ C₀ * m^(1/10000:ℝ)) (hf : Fibered fun j => f j ω)
    (hF : S.drift ω ^ 2 ≤ d → ∃ c : Fin q → ℝ, (∀ b, Splits K (fun j => S.F j ω)
      (fun j => j < K ∧ f j ω = b ∧ ¬ Stop (fun j => f j ω) j) (c b)) ∧
        ∑ b, c b ^ 2 ≤ m^(-2*ζ) * d) :
    Path ζ C₀ m κ μ d c₀ (σ ω) K q (fun j => S.later σ j ω) (fun j => S.M j ω) (fun j => S.F j ω)
      (fun j => S.D j ω) (fun j => S.A j ω) (fun j => S.noise j ω) S.finish (fun j => f j ω)
      (S.jump ω) (S.upper ω) (S.rough ω) (S.column ω) :=
  (S.path_of_charge S.charge hc hd hm σ h hq hf hF).original

end System

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
