module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Formal

/-! Every coordinate of the feedback convolution preserves the set of scalar modes. A basis is used only in the finite coefficient algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Module Matrix
open scoped Classical

variable {ι σ J : Type} [CommRing J] [Algebra ℝ J] {p : ℕ} {S : Set ℝ}

def Rates (p : ℕ) (S : Set ℝ) (y : ℕ → ι → J) : Prop :=
  ∀ i (μ : Dual ℝ J), Modes p S (fun n => μ (y n i))

def FiniteCost (A : ℕ → Matrix σ ι J) : Prop :=
  ∀ i j (μ : Dual ℝ J), Summable fun n => μ (A n i j)

variable {y v : ℕ → ι → J} {A : ℕ → Matrix σ ι J}

theorem Rates.sub (h : Rates p S y) (g : Rates p S v) : Rates p S (y-v) := by
  intro i μ
  simp only [Pi.sub_apply,map_sub]
  exact (h i μ).sub (g i μ)

theorem Rates.of_delta {d : ℕ} (h : (delta p)^[d] y = 0) : Rates p {1} y := by
  intro i μ
  induction d generalizing y with
  | zero =>
    change y = 0 at h
    rw [h]
    simp only [Pi.zero_apply,map_zero]
    exact .small tendsto_const_nhds
  | succ d ih =>
    rw [Function.iterate_succ_apply] at h
    apply Modes.lift (c := 1) rfl
    change Modes p {1} (fun n => μ (y (n+p) i) - 1 * μ (y n i))
    simpa only [delta,Pi.sub_apply,map_sub,one_mul] using ih h

variable [Fintype ι]

omit [Algebra ℝ J] in
theorem history_sub (A : ℕ → Matrix σ ι J) (y v : ℕ → ι → J) :
    history A (y-v) = history A y - history A v := by
  funext n
  simp only [history,Pi.sub_apply,Matrix.mulVec_sub,Finset.sum_sub_distrib]

variable [FiniteDimensional ℝ J]

theorem coordinate_sum (a x : ℕ → J) (μ : Dual ℝ J) (n : ℕ) :
    let b := finBasis ℝ J
    μ (∑ j ∈ Finset.range n, a j * x (n-1-j)) =
      ∑ k, convolve (fun j => b.coord k (a j))
        (fun l => μ (b k * x l)) n := by
  intro b
  rw [map_sum]
  simp only [convolve]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← b.sum_repr (a j),sum_mul,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc,map_smul,smul_eq_mul]
  rfl

theorem Rates.history (h : Rates p S y) (hA : FiniteCost A) : Rates p S (Pole.history A y) := by
  intro i μ
  have he (n) : μ (Pole.history A y n i) =
      ∑ k, μ (∑ j ∈ Finset.range n, A j i k * y (n-1-j) k) := by
    simp only [Pole.history,Finset.sum_apply,mulVec,dotProduct,map_sum]
    rw [sum_comm]
  simp only [he]
  refine modes_sum univ (fun k n => μ (∑ j ∈ Finset.range n, A j i k * y (n-1-j) k)) ?_
  intro k _
  change Modes p S (fun n => μ (∑ j ∈ Finset.range n,
    (fun j => A j i k) j * (fun l => y l k) (n-1-j)))
  simp_rw [coordinate_sum (fun j => A j i k) (fun l => y l k) μ]
  let b := finBasis ℝ J
  exact modes_sum univ _ (fun l _ =>
    (h k (μ.comp (LinearMap.mulLeft ℝ (b l)))).convolve (hA i k (b.coord l)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
