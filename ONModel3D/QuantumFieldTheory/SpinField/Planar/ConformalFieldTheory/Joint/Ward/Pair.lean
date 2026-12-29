module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Flux.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Variation

/-! # Magnetic pairs in place of one label

A finite family of antipodal magnetic pairs replaces the first label of
every word, with all position derivatives and uniformly on compact sets of
separated positions. The current and the stress tensor are two examples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

open Current.Assembly (cons_injective)

variable {G : Mixed} {ι : Type} {n : ℕ} {x : Config 2 (n+1)} {m : Label}

/-- Colors, directions and scale factors of a finite family of pairs. -/
structure Pairs (ι : Type) where
  /-- Color of the leg on the positive side. -/
  first : ι → Fin 2
  /-- Color of the leg on the negative side. -/
  second : ι → Fin 2
  /-- Direction from the center to the first leg. -/
  shift : ι → Point 2
  /-- Coefficient at a given half-width. -/
  factor : ι → ℝ → ℝ
  shift_ne : ∀ k, shift k ≠ 0

namespace Pairs

variable (D : Pairs ι)

/-- Labels with both legs in front. -/
def word (l : Fin n → Label) (k : ι) : Fin (n+2) → Label :=
  Fin.cons (spin (D.first k)) (Fin.cons (spin (D.second k)) l)

/-- Both legs at the given half-width from the first position. -/
def point (h : ℝ) (x : Config 2 (n+1)) (k : ι) : Config 2 (n+2) :=
  Fin.cons (x 0 + h • D.shift k) (Fin.cons (x 0 - h • D.shift k) (Fin.tail x))

/-- The combination of the pair words. -/
def value [Fintype ι] (G : Mixed) (h : ℝ) (l : Fin n → Label) (x : Config 2 (n+1)) : ℝ :=
  ∑ k, D.factor k h * G (n+2) (D.word l k) (D.point h x k)

/-- The pairs converge to one label against all other insertions. -/
def Splits [Fintype ι] (G : Mixed) (m : Label) : Prop :=
  ∀ n (l : Fin n → Label) (I : List (Fin (n+1) × Fin 3)) (A : Set (Config 2 (n+1))),
    IsCompact A → (∀ x ∈ A, Function.Injective x) → ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ x ∈ A, |partialDerivatives I (D.value G h l) x -
        partialDerivatives I (G (n+1) (Fin.cons m l)) x| < ε

theorem point_succ (h : ℝ) (x : Config 2 (n+1)) (k : ι) (j : Fin n) :
    D.point h x k j.succ.succ = x j.succ := by
  simp only [point, Fin.cons_succ, Fin.tail]

theorem point_derivative (h : ℝ) (x : Config 2 (n+1)) (k : ι) :
    HasFDerivAt (fun z => D.point h z k) (Stress.WardFlux.StressAction.duplicate n) x := by
  have he : (fun z : Config 2 (n+1) => D.point h z k) =
      fun z => Stress.WardFlux.StressAction.duplicate n z + D.point h 0 k := by
    funext z j
    rw [Stress.WardFlux.StressAction.duplicate_apply]
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      simp [point, Fin.tail, sub_eq_add_neg]
  rw [he]
  exact (Stress.WardFlux.StressAction.duplicate n).hasFDerivAt.add_const _

private theorem leg_tendsto (x : Config 2 (n+1)) (k : ι) :
    Tendsto (fun h : ℝ => x 0 + h • D.shift k) (𝓝[>] 0) (𝓝 (x 0)) ∧
      Tendsto (fun h : ℝ => x 0 - h • D.shift k) (𝓝[>] 0) (𝓝 (x 0)) := by
  have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun h : ℝ => h • D.shift k) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using hz.smul_const (D.shift k)
  constructor
  · simpa only [add_zero] using (tendsto_const_nhds (x := x 0)).add hs
  · simpa only [sub_zero] using (tendsto_const_nhds (x := x 0)).sub hs

theorem distinct [Finite ι] (hx : Function.Injective x) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k, Function.Injective (D.point h x k) := by
  refine eventually_all.mpr fun k => ?_
  have hn (j : Fin n) : x 0 ≠ Fin.tail x j := fun h => Fin.succ_ne_zero j (hx h).symm
  have ht : Function.Injective (Fin.tail x) := hx.comp (Fin.succ_injective n)
  filter_upwards [self_mem_nhdsWithin,
    eventually_all.mpr fun j => (D.leg_tendsto x k).1.eventually_ne (hn j),
    eventually_all.mpr fun j => (D.leg_tendsto x k).2.eventually_ne (hn j)] with h hh h₁ h₂
  refine cons_injective (cons_injective ht h₂) fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · intro he
    rw [Fin.cons_zero] at he
    have hz : (2*h) • D.shift k = 0 := by
      have hs : h • D.shift k + h • D.shift k = 0 := by
        have := congrArg (fun p => p - x 0 + h • D.shift k) he
        simpa using this
      rw [two_mul, add_smul, hs]
    have hh' : (0:ℝ) < h := hh
    exact D.shift_ne k ((smul_eq_zero.mp hz).resolve_left (by positivity))
  · rw [Fin.cons_succ]
    exact h₁ j

/-- Both legs see the constant value of a cutoff at the center. -/
theorem captured [Finite ι] {f : Point 2 → ℝ} {c : Fin (n+1) → ℝ}
    (he : ∀ i, f =ᶠ[𝓝 (x i)] fun _ => c i) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k j, f =ᶠ[𝓝 (D.point h x k j)] fun _ =>
      (Fin.cons (c 0) c : Fin (n+2) → ℝ) j := by
  refine eventually_all.mpr fun k => ?_
  filter_upwards [(D.leg_tendsto x k).1.eventually (he 0).eventuallyEq_nhds,
    (D.leg_tendsto x k).2.eventually (he 0).eventuallyEq_nhds] with h h₁ h₂ j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simpa only [point, Fin.cons_zero] using h₁
  · simpa only [point, Fin.cons_succ, Fin.cons_zero] using h₂
  · simpa only [point_succ, Fin.cons_succ] using he j.succ

end Pairs

variable {Δ Bj Bt : ℝ} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)}

/-- The antisymmetric pair along a unit vector. -/
def currentPairs (Δ B : ℝ) (v : Point 2) (hv : radius v = 1) : Pairs Bool where
  first s := if s then 1 else 0
  second s := if s then 0 else 1
  shift _ := -v
  factor s h := (if s then -1 else 1) * ((2*h)^(2*Δ-2) / (8*Real.pi*B))
  shift_ne _ := by
    rw [neg_ne_zero]
    rintro rfl
    simp [radius] at hv

theorem currentPairs_splits (hs : IsSplit Δ Bj Bt P Q G) {v : Point 2} (hv : radius v = 1) :
    (currentPairs Δ Bj v hv).Splits G (axial v) := by
  intro n l I A hA hi ε hε
  have he (h : ℝ) : (currentPairs Δ Bj v hv).value G h l = splitPair G Δ Bj h v l := by
    funext x
    simp only [Pairs.value, Fintype.sum_bool, currentPairs, Pairs.word, Pairs.point, splitPair,
      ite_true, Bool.false_eq_true, ite_false, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  simp only [he]
  exact (hs.pair n l I A hA hi ε hε).mono fun h hh => hh v hv

/-- The six pairs along the face diagonals, summed over the two colors. -/
def tensorPairs (Δ B : ℝ) (T : Stress.Tensor) : Pairs (Fin 3 × Bool × Fin 2) where
  first k := k.2.2
  second k := k.2.2
  shift k := Stress.faceDirection k.1 k.2.1
  factor k h := (-(3*Δ) / (8*Real.pi*B)) * ((2*h)^(2*Δ-3) / 2) * Stress.weight T k.1 k.2.1
  shift_ne k := Stress.faceDirection_ne_zero k.1 k.2.1

theorem tensorPairs_splits (hs : IsSplit Δ Bj Bt P Q G) {T : Stress.Tensor} (hT : T.IsSymm) :
    (tensorPairs Δ Bt T).Splits G (.inr T) := by
  intro n l I A hA hi ε hε
  have he (h : ℝ) : (tensorPairs Δ Bt T).value G h l = splitTensor G Δ Bt h T l := by
    funext x
    simp only [Pairs.value, Fintype.sum_prod_type, tensorPairs, Pairs.word, Pairs.point,
      splitTensor, Finset.mul_sum, mul_assoc]
  simp only [he]
  exact hs.quad n l T hT I A hA hi ε hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
