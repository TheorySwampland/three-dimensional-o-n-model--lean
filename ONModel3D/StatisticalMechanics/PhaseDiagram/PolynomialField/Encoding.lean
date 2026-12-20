module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Reading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.SpinKernel

/-! Four ordered tensor powers for the joint polynomial reading in
embedding/polynomial.md, lines 26–51 and 100–106. Each degree contributes
one quarter of the squared norm, and degree one recovers the original spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

abbrev Word (N : ℕ+) := Σ d : Fin 4, Fin (d.val + 1) → Fin N

theorem word_nonempty (N : ℕ+) : Nonempty (Word N) :=
  ⟨⟨0, fun _ => ⟨0, N.property⟩⟩⟩

def width (N : ℕ+) : ℕ+ :=
  ⟨Fintype.card (Word N), Fintype.card_pos_iff.mpr (word_nonempty N)⟩

def index (N : ℕ+) : Word N ≃ Fin (width N) := Fintype.equivFin (Word N)

def encodeVector (N : ℕ+) (v : Spin N) : SpinSpace (width N) :=
  WithLp.toLp 2 fun j => 1 / 2 * ∏ i, v.val (((index N).symm j).2 i)

theorem encodeVector_apply (N : ℕ+) (v : Spin N) (w : Word N) :
    encodeVector N v (index N w) = 1 / 2 * ∏ i, v.val (w.2 i) := by
  let f := fun q : Word N => 1 / 2 * ∏ i, v.val (q.2 i)
  exact congrArg f ((index N).symm_apply_apply w)

theorem norm_encodeVector (N : ℕ+) (v : Spin N) : ‖encodeVector N v‖ = 1 := by
  have hs (d : Fin 4) : (∑ p : Fin (d.val + 1) → Fin N, (∏ i, v.val (p i))^2) = 1 :=
    monomial_sq_sum (spinCoordinate N) (spin_unit N) (d.val + 1) v
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    ← Equiv.sum_comp (index N) (fun j => (encodeVector N v j)^2)]
  simp only [encodeVector_apply, mul_pow, ← Finset.mul_sum]
  rw [Fintype.sum_sigma]
  simp only [hs]
  norm_num

def encode (N : ℕ+) (v : Spin N) : Spin (width N) :=
  ⟨encodeVector N v, mem_sphere_zero_iff_norm.mpr (norm_encodeVector N v)⟩

theorem encode_apply (N : ℕ+) (v : Spin N) (w : Word N) :
    (encode N v).val (index N w) = 1 / 2 * ∏ i, v.val (w.2 i) :=
  encodeVector_apply N v w

theorem polynomial_encode (N : ℕ+) (j : Fin (width N)) :
    IsPolynomial (fun v => (encode N v).val j) := by
  obtain ⟨w, rfl⟩ := (index N).surjective j
  simp only [encode_apply]
  exact (IsPolynomial.prod Finset.univ (f := fun i v => v.val (w.2 i))
    (fun i _ => IsPolynomial.coordinate (w.2 i))).smul _

theorem continuous_encode (N : ℕ+) : Continuous (encode N) := by
  apply continuous_induced_rng.mpr
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (width N) => ℝ)).comp
    (continuous_pi fun j => (polynomial_encode N j).continuous)

def firstIndex (N : ℕ+) (j : Fin N) : Fin (width N) :=
  index N ⟨0, fun _ => j⟩

theorem two_mul_encode_first (N : ℕ+) (v : Spin N) (j : Fin N) :
    2 * (encode N v).val (firstIndex N j) = v.val j := by
  rw [firstIndex, encode_apply]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
