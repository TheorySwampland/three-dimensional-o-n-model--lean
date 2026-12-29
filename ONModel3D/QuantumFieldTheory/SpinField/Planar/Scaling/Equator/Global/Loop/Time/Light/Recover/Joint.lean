module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Unitary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Split

/-! # Strong recovery of the two algebras from the same matrix array -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix
open scoped Matrix.Norms.L2Operator
open Filter Ultra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}
  {ι : Type*} {I J K : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  [∀ i, DecidableEq (K i)] {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}
  {W : ∀ i, Matrix (I i × J i) (K i) ℝ}

theorem joint (U : Ultrafilter ι) (V : H →ₗᵢ[ℂ] Ultra.Space U (Wave.Family I J K))
    {n : ι → ℕ} (hn : Tendsto n U atTop)
    (hw : ∀ i, ρ i = W i * (W i)ᵀ)
    (hv : Wave.Rep U (fun i => (W i).map Complex.ofReal) (V Ω))
    (hA : Outside U V (fun i => Wave.west (I := I i) (J i) (K i)) A)
    (hB : Outside U V (fun i => Wave.east (J := J i) (I i) (K i)) B) :
    Strong U ρ Ω A B := by
  apply strong_of_finite U V hw hv
  · intro a ha s
    let c := westChart U I J K
    have h := hA.transport c (fun i => Wave.rows (A := I i) (J i × K i))
      (.of_forall fun i _ => westChart_rows U I J K i)
    obtain ⟨X,C,hX,hm⟩ := of_exterior U (view c V) hn h s a ha
    refine ⟨X,C,hX,fun x hx => ?_⟩
    rw [← west_lift U J K X hX]
    exact transport_action c V _ (hm x hx)
  · intro b hb s
    let c := eastChart U I J K
    have h := hB.transport c (fun i => Wave.rows (A := J i) (I i × K i))
      (.of_forall fun i _ => eastChart_rows U I J K i)
    obtain ⟨Y,C,hY,hm⟩ := of_exterior U (view c V) hn h s b hb
    refine ⟨Y,C,hY,fun x hx => ?_⟩
    rw [← east_lift U I K Y hY]
    exact transport_action c V _ (hm x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
