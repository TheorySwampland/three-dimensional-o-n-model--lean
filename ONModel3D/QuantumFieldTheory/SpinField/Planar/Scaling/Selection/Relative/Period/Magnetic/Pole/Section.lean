module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Surjective

/-! Lift the residual impulse section. This gives an invertible change of basis and the period conjugacy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open Network.Flow.Mark (Chain)
open scoped Classical

variable {ι κ τ J X : Type} [CommRing J] [Algebra ℝ J] [Fintype ι]
    [Fintype τ] [DecidableEq τ] {ρ : J →ₐ[ℝ] ℝ}

theorem lift_section {N : ℕ} (hn : (RingHom.ker ρ.toRingHom)^N = ⊥)
    {Y : Matrix τ ι J} (h : Function.Surjective (Y.map ρ).mulVec) :
    ∃ L : Matrix ι τ J, Y*L = 1 := by
  choose f hf using fun j => h (Pi.single j 1)
  let R : Matrix ι τ J := Matrix.of fun i j => algebraMap ℝ J (f j i)
  have he : (Y * R).map ρ = 1 := by
    ext i j
    rw [Matrix.map_mul,Matrix.mul_apply,Matrix.one_apply]
    have hj := congrFun (hf j) i
    rw [Pi.single_apply,Matrix.mulVec,dotProduct] at hj
    simpa only [Matrix.map_apply,R,Matrix.of_apply,AlgHom.commutes,
      Algebra.algebraMap_self_apply,eq_comm] using hj
  obtain ⟨V,hV⟩ := invert hn he
  exact ⟨R*V,by rw [← Matrix.mul_assoc,hV]⟩

variable [Fintype κ] [AddCommGroup X] [Module J X] [FiniteDimensional ℝ J]
    {a : Chain κ J X} {S : Matrix κ ι J} {P : Matrix ι κ J}
    {Q : Matrix τ ι J} {U : Matrix ι τ J} {A T : Matrix τ τ J}
    {p : ℕ} {z : ι → ℕ → ι → J} {W C : Matrix τ τ J} {E : Matrix τ ι J}
    (g : Regular ρ p Q (step a (row a P) S) U A T)
    (h : ∀ j, Capture a S P p (trigger a S j) (z j))
    (hs : ∀ y, P *ᵥ S *ᵥ y = y) (he : Enclosed a S P)
    (h₀ : ∀ j, Q *ᵥ z j 0 = W *ᵥ E.col j)

include g h hs he h₀ in
theorem pulse_section : IsUnit W ∧ ∃ R : Matrix ι τ J, E*R = 1 := by
  obtain ⟨N,hN⟩ := g.nil
  have hv : Function.Surjective ((W*E).map ρ).mulVec := by
    have hh := pulse_surjective g h hs he
    simp only [h₀] at hh
    exact hh
  obtain ⟨L,hL⟩ := lift_section hN hv
  rw [Matrix.mul_assoc] at hL
  have hL' := mul_eq_one_comm.mp hL
  exact ⟨(⟨W,E*L,hL,hL'⟩ : Units (Matrix τ τ J)).isUnit,L*W,by rw [← Matrix.mul_assoc,hL']⟩

include g h h₀ in
theorem period_law (h₁ : ∀ j, Q *ᵥ z j p = W *ᵥ C *ᵥ E.col j)
    {R : Matrix ι τ J} (hr : E*R = 1) : W*C = T^p*W := by
  have hm : W*C*E = T^p*W*E := by
    ext i j
    have ht := (h j).power g p
    rw [h₁,h₀,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at ht
    exact congrFun ht i
  have hy := congrArg (· * R) hm
  rwa [Matrix.mul_assoc (W*C),Matrix.mul_assoc (T^p*W),hr,Matrix.mul_one,Matrix.mul_one] at hy

omit [Algebra ℝ J] [FiniteDimensional ℝ J] [Fintype κ] in
theorem section_ext {R : Matrix ι τ J} (hr : E*R = 1)
    {x y : τ → J} (h : ∀ j, x ⬝ᵥ E.col j = y ⬝ᵥ W *ᵥ E.col j) (v : τ → J) :
    x ⬝ᵥ v = y ⬝ᵥ W *ᵥ v := by
  have he : probeMatrix x * E = probeMatrix y * (W * E) := by
    ext i j
    exact h j
  have hh := congrArg (· * R) he
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,hr,Matrix.mul_one,Matrix.mul_one] at hh
  have hh' := congrArg (fun A : Matrix Unit τ J => A *ᵥ v) hh
  rw [← Matrix.mulVec_mulVec] at hh'
  exact congrFun hh' ()

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
