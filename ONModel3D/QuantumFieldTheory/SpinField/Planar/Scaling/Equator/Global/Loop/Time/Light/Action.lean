module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Lattice

/-! Choose the matrix for each letter once. Its forward action
on the right-hand reading gives the joint word, while the adjoint
at the amplitude gives the marginal words for the reference state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift

open Filter Matrix
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}
    {ι : Type*} {I J K : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
    {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}
    {W : ∀ i, Matrix (I i × J i) (K i) ℝ}

theorem strong_of_action (hw : ∀ i, ρ i = W i * (W i)ᵀ)
    (P : (∀ i, Matrix (I i × J i) (K i) ℂ) → H → Prop)
    (hgram : ∀ u v x y, P u x → P v y →
      Tendsto (fun i => pairing (u i) (v i)) l (𝓝 (inner ℂ x y)))
    (hv : P (fun i => (W i).map Complex.ofReal) Ω)
    (hA : ∀ a ∈ A, ∃ X : ∀ i, Matrix (I i) (I i) ℂ,
      (∀ u x, P u x → P (fun i => west (X i) (u i)) (a x)) ∧
      P (fun i => west (star (X i)) ((W i).map Complex.ofReal)) ((star a) Ω))
    (hB : ∀ b ∈ B, ∃ Y : ∀ i, Matrix (J i) (J i) ℂ,
      (∀ u x, P u x → P (fun i => east (Y i) (u i)) (b x)) ∧
      P (fun i => east (star (Y i)) ((W i).map Complex.ofReal)) ((star b) Ω)) :
    Strong l ρ Ω A B := by
  apply Strong.of_moments
  intro u
  choose X hx hx' using fun j => hA _ (u.mem_left j)
  choose Y hy hy' using fun j => hB _ (u.mem_right j)
  have hj (j : Fin u.n) := hx j _ _ (hy j _ _ hv)
  refine ⟨fun i j => X j i,fun i j => Y j i,?_⟩
  constructor
  · intro j
    exact (hgram _ _ _ _ hv (hj j)).congr fun i =>
      (linear_eq (hw i) (X j i) (Y j i)).symm
  · intro j k
    exact (hgram _ _ _ _ (hj j) (hj k)).congr fun i =>
      (joint_eq (hw i) (X j i) (Y j i) (X k i) (Y k i)).symm
  · intro j k
    exact (hgram _ _ _ _ (hx' j) (hx' k)).congr fun i =>
      (left_eq (hw i) (X j i) (X k i)).symm
  · intro j k
    exact (hgram _ _ _ _ (hy' j) (hy' k)).congr fun i =>
      (right_eq (hw i) (Y j i) (Y k i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift
