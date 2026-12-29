module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Action

/-! # Recovery from simultaneous action on finitely many vectors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Filter Matrix
open scoped Matrix.Norms.L2Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}
  {ι : Type*} {I J K : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  [∀ i, DecidableEq (K i)] {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}
  {W : ∀ i, Matrix (I i × J i) (K i) ℝ}

theorem strong_of_finite (U : Ultrafilter ι) (V : H →ₗᵢ[ℂ] Ultra.Space U (Wave.Family I J K))
    (hw : ∀ i, ρ i = W i * (W i)ᵀ)
    (hv : Wave.Rep U (fun i => (W i).map Complex.ofReal) (V Ω))
    (hA : ∀ a ∈ A, ∀ s : Finset H, ∃ X : ∀ i, Matrix (I i) (I i) ℂ,
      ∃ C : ℝ, ∃ hX : ∀ i, ‖X i‖ ≤ C, ∀ x ∈ s,
        Ultra.operator U (Wave.westSeq J K X hX) (V x) = V (a x) ∧
        star (Ultra.operator U (Wave.westSeq J K X hX)) (V x) = V (star a x))
    (hB : ∀ b ∈ B, ∀ s : Finset H, ∃ Y : ∀ i, Matrix (J i) (J i) ℂ,
      ∃ C : ℝ, ∃ hY : ∀ i, ‖Y i‖ ≤ C, ∀ x ∈ s,
        Ultra.operator U (Wave.eastSeq I K Y hY) (V x) = V (b x) ∧
        star (Ultra.operator U (Wave.eastSeq I K Y hY)) (V x) = V (star b x)) :
    Strong U ρ Ω A B := by
  classical
  apply Strong.of_moments
  intro u
  let s := insert Ω (Finset.univ.image fun j : Fin u.n => u.right j Ω)
  have hΩ : Ω ∈ s := Finset.mem_insert_self _ _
  have hmem (j : Fin u.n) : u.right j Ω ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  choose X CX hX hx using fun j => hA _ (u.mem_left j) s
  choose Y CY hY hy using fun j => hB _ (u.mem_right j) {Ω}
  let w (i : ι) := (W i).map Complex.ofReal
  have hright (j : Fin u.n) :
      Wave.Rep U (fun i => Lift.east (Y j i) (w i)) (V (u.right j Ω)) := by
    simpa only [(hy j Ω (Finset.mem_singleton_self Ω)).1] using hv.east (Y j) (hY j)
  have hjoint (j : Fin u.n) :
      Wave.Rep U (fun i => Lift.west (X j i) (Lift.east (Y j i) (w i)))
        (V (u.left j (u.right j Ω))) := by
    simpa only [(hx j _ (hmem j)).1] using (hright j).west (X j) (hX j)
  have hleftAdj (j : Fin u.n) :
      Wave.Rep U (fun i => Lift.west (star (X j i)) (w i)) (V ((star (u.left j)) Ω)) := by
    simpa only [(hx j Ω hΩ).2] using hv.star_west (X j) (hX j)
  have hrightAdj (j : Fin u.n) :
      Wave.Rep U (fun i => Lift.east (star (Y j i)) (w i)) (V ((star (u.right j)) Ω)) := by
    simpa only [(hy j Ω (Finset.mem_singleton_self Ω)).2] using hv.star_east (Y j) (hY j)
  refine ⟨fun i j => X j i, fun i j => Y j i, ?_⟩
  constructor
  · intro j
    simpa only [LinearIsometry.inner_map_map] using (hv.gram (hjoint j)).congr fun i =>
      (Lift.linear_eq (hw i) (X j i) (Y j i)).symm
  · intro j k
    simpa only [LinearIsometry.inner_map_map] using ((hjoint j).gram (hjoint k)).congr fun i =>
      (Lift.joint_eq (hw i) (X j i) (Y j i) (X k i) (Y k i)).symm
  · intro j k
    simpa only [LinearIsometry.inner_map_map] using ((hleftAdj j).gram (hleftAdj k)).congr fun i =>
      (Lift.left_eq (hw i) (X j i) (X k i)).symm
  · intro j k
    simpa only [LinearIsometry.inner_map_map] using ((hrightAdj j).gram (hrightAdj k)).congr fun i =>
      (Lift.right_eq (hw i) (Y j i) (Y k i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
