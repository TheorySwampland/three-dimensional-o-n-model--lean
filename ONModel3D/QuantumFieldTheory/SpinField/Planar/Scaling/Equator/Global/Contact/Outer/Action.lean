module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Products
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Lattice

/-! Build the four comparison moments on the common square-root
amplitude before projecting to the physical vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Topology Kronecker

open PulseWord.Algebra
open Loop.Time.Light.Lift (expect pairing west east linear_eq joint_eq left_eq right_eq)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : VonNeumannAlgebra H} {Ω : H}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {n : ℕ} {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}
  {X : ∀ i, Fin n → Matrix (I i) (I i) ℝ}
  {Y : ∀ i, Fin n → Matrix (J i) (J i) ℝ}
  {K : ι → Type*} [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  {W : ∀ i, Matrix (I i × J i) (K i) ℝ}

theorem of_action (hw : ∀ i, ρ i = W i * (W i)ᵀ)
    (R : (∀ i, Matrix (I i × J i) (K i) ℂ) → E → Prop)
    (hgram : ∀ u v x y, R u x → R v y →
      Tendsto (fun i => pairing (u i) (v i)) l (𝓝 (inner ℂ x y)))
    (P : E →L[ℂ] H) (hp : ‖P‖ ≤ 1) (ω : E)
    (hv : R (fun i => (W i).map Complex.ofReal) ω)
    (hΩ : ∀ z, inner ℂ ω z = inner ℂ Ω (P z))
    (a b : Fin n → H →L[ℂ] H) (ha : ∀ j, a j ∈ A) (hb : ∀ j, b j ∈ B)
    (x y z : Fin n → E)
    (hx : ∀ j, R (fun i => west (star ((X i j).map Complex.ofReal)) ((W i).map Complex.ofReal)) (x j))
    (hy : ∀ j, R (fun i => east (star ((Y i j).map Complex.ofReal)) ((W i).map Complex.ofReal)) (y j))
    (hz : ∀ j, R (fun i => west ((X i j).map Complex.ofReal)
      (east ((Y i j).map Complex.ofReal) ((W i).map Complex.ofReal))) (z j))
    (h₁ : ∀ j, P (x j) = star (a j) Ω) (h₂ : ∀ j, P (y j) = star (b j) Ω)
    (h₃ : ∀ j, P (z j) = a j (b j Ω)) :
    Nonempty (Record l ρ Ω A B X Y E) := by
  refine ⟨⟨P,hp,a,b,ha,hb,x,y,z,h₁,h₂,h₃,?_,?_,?_,?_⟩⟩
  · intro j
    have hh := hgram _ _ _ _ hv (hz j)
    rw [hΩ,h₃] at hh
    exact hh.congr fun i => (linear_eq (hw i) _ _).symm
  · intro j k
    exact (hgram _ _ _ _ (hz j) (hz k)).congr fun i =>
      (joint_eq (hw i) ((X i j).map Complex.ofReal) ((Y i j).map Complex.ofReal)
        ((X i k).map Complex.ofReal) ((Y i k).map Complex.ofReal)).symm
  · intro j k
    exact (hgram _ _ _ _ (hx j) (hx k)).congr fun i =>
      (left_eq (hw i) _ _).symm
  · intro j k
    exact (hgram _ _ _ _ (hy j) (hy k)).congr fun i =>
      (right_eq (hw i) _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
