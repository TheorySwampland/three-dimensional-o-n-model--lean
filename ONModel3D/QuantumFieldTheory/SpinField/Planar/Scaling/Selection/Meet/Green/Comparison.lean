module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Source

/-! Close the finite-window system using the local inverse and the
nonlinear source in their respective seminorms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

section
variable {ι H G X I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {a d : ι → ℝ} {r : I → ι → ℝ} {m : ℕ}

/-- Tests for a target seminorm. The comparison may involve a different
source seminorm and an arbitrarily large fixed outer window. The matrix
perturbation only tends to zero, with no prescribed rate. -/
def Estimates (H G X : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (l : Filter ι) (a : ι → ℝ) (m : ℕ) (d : ι → ℝ) (r : I → ι → ℝ) : Prop :=
  ∃ K > (0:ℝ), ∃ ρ > (0:ℝ), ∃ L ≥ (0:ℝ), ∀ᶠ D in atTop,
    ∃ k, ∃ B ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧
      ∀ᶠ s in l, 0 ≤ δ s ∧ Test H G X a s m D K ρ L B C (δ s) (d s) (r k s)

theorem Estimates.solve (h : Estimates H G X l a m d r) (ha : PositiveScale l a) :
    ∃ k, d =O[l] fun s => rate a (-1/8) s * (‖r k s‖ + rate a (m+1) s) := by
  obtain ⟨K,hK,ρ,hρ,L,hL,hD⟩ := h
  obtain ⟨γ,hγ,hu,h₁⟩ := discount_choice hρ hL
  obtain ⟨D,⟨hd,hm⟩,k,B,hB,C,hC,δ,hδ,ht⟩ := ((segment_choice hγ L m).and hD).exists
  have he := (hδ.const_mul (inverseCost γ ρ K)).mul_const (exp γ)
  rw [mul_zero,zero_mul] at he
  refine ⟨k,IsBigO.of_bound (C * (2*inverseCost γ ρ K) * (C+K*B)) ?_⟩
  filter_upwards [he.eventually_le_const (show (0:ℝ) < 1/2 by norm_num), ht, ha.large]
    with s hs h₂ hv
  rw [Real.norm_of_nonneg (mul_nonneg (rate_pos _ _ _).le
    (add_nonneg (norm_nonneg _) (rate_pos _ _ _).le))]
  exact h₂.2.bound hK hB hC h₂.1 hγ hu h₁ hd hm (zero_le_one.trans hv) hs

theorem Estimates.bounded (h : Estimates H G X l a m d r) (ha : PositiveScale l a) :
    d =O[l] fun _ => (1:ℝ) := by
  obtain ⟨K,_,ρ,_,L,_,hD⟩ := h
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨D,hd,k,B,hB,C,hC,δ,hδ,he⟩ := ((ht.eventually_ge_atTop L).and hD).exists
  apply IsBigO.of_bound (C*B)
  filter_upwards [he,ha.large] with s hs hw
  obtain ⟨P,A,A',z,i,_,_,hz,hi,hu⟩ := hs.2
  have hj : i.natAbs ≤ depth a D s := Nat.cast_le.mp
    (hi.trans ((mul_le_mul_of_nonneg_right hd (zero_le_one.trans hw)).trans (lower_depth a D s)))
  rw [norm_one,mul_one]
  exact hu.trans (mul_le_mul_of_nonneg_left (hz.prior _ hj) hC)

end

section
variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {a d r : ι → ℝ} {m : ℕ}

/-- A tested pair of local equations in the chosen seminorms.
The real equation may be expanded at an order n higher than the
formal comparison. The latter is checked degree by degree. -/
structure Equation (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (l : Filter ι) (a : ι → ℝ) (m : ℕ) (d r : ι → ℝ) where
  y : ι → E
  x : ι → F
  u : ι → G
  p : ι → FormalMultilinearSeries ℝ E F
  q : ι → FormalMultilinearSeries ℝ F G
  w : ι → FormalMultilinearSeries ℝ E G
  n : ℕ
  large : m ≤ n
  letter : ∀ᶠ s in l, ‖y s‖ ≤ a s
  initial : ∀ s, p s 0 = 0
  scale : Input l a x
  previous : Controlled l a p
  update : Controlled l a q
  error : (fun s => x s - jet p m y s) =O[l] d
  actual : (fun s => u s - jet q n x s) =O[l] rate a (m+1/2)
  formal : ∀ i ∈ range (m+1), (fun s => (q s).comp (p s) i - w s i) =O[l] rate a (m+1/2)
  test : r =O[l] residual q x u p w m y

theorem Equation.bound (h : Equation E F G l a m d r) (ha : PositiveScale l a)
    (hm : 1 ≤ m) :
    r =O[l] fun s => rate a (3/4) s * ‖d s‖ + rate a (m+1/2) s :=
  h.test.trans (source ha h.letter h.previous h.update h.initial h.scale hm h.large
    h.error h.actual h.formal)

end

variable {ι J I E F G H R X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι} {a : ι → ℝ}
    {d : J → ι → ℝ} {r : I → ι → ℝ} {m : ℕ}

/-- The interior bootstrap follows from the three-row kernel tests
and the real and formal one-step equations. -/
theorem interior (ha : PositiveScale l a) (hm : 1 ≤ m)
    (hs : ∀ j, Estimates H R X l a m (d j) r)
    (he : ∀ i, ∃ j, Nonempty (Equation E F G l a m (d j) (r i))) :
    Interior l a m d r where
  coarse j := (hs j).bounded ha
  solve j := (hs j).solve ha
  source i := by
    obtain ⟨j,⟨h⟩⟩ := he i
    exact ⟨j,h.bound ha hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
