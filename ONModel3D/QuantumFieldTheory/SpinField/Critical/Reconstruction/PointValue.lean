module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.PointGeometry

/-! The vacuum coefficient of an uncut real word is the original
ordered moment density. Translation covariance removes the common
positive time offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Rotation OSReconstruction QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Rotation.Kernel N}
  {i : Fin 3} {h : Reflected M (coordinateFieldMirror i)} {k : ℕ}

private theorem kernel_cast {m : ℕ} (K : Rotation.Kernel N) (hk : m = k)
    (l : Fin m → Fin N) (b : Fin k → Fin N) (x : Config 2 m) (y : Config 2 k)
    (hl : ∀ j, l (Fin.cast hk.symm j) = b j) (hx : ∀ j, x (Fin.cast hk.symm j) = y j) :
    K m l x = K k b y := by
  subst m
  exact congrArg₂ (K k) (funext hl) (funext hx)

theorem vacuum_vector (V : PointFamily h K) (l : Fin k → Fin N)
    (x : Config 2 k) (hx : Positive i x) : ⟪V.vacuum,V.vector k l x⟫_ℂ = K k l x := by
  have he : Positive i (Fin.elim0 : Config 2 0) :=
    ⟨fun j => Fin.elim0 j, fun {a} => Fin.elim0 a⟩
  rw [PointFamily.vacuum,V.gram _ _ he hx]
  apply congrArg Complex.ofReal
  apply kernel_cast _ (Nat.zero_add k)
  · intro j
    rw [show Fin.cast (Nat.zero_add k).symm j = Fin.natAdd 0 j by ext; simp,Fin.append_right]
  · intro j
    rw [show Fin.cast (Nat.zero_add k).symm j = Fin.natAdd 0 j by ext; simp,Fin.append_right]

def realValue (K : Rotation.Kernel N) (l : Fin (k+1) → Fin N) (τ : Fin k → ℝ)
    (y : Section43SpatialSpace 2 k) : ℂ :=
  K (k+1) l (diffVarSection 2 k ((nPointTimeSpatialCLE 2 k).symm (τ,y)))

theorem vacuum_points {h : Reflected M (coordinateFieldMirror 0)} (V : PointFamily h K)
    (hd : ChartDensity M K) (l : Fin (k+1) → Fin N)
    {t : ℝ} (ht : 0 < t) {τ : Fin k → ℝ} (hτ : ∀ j, t < τ j) (y : Section43SpatialSpace 2 k) :
    ⟪V.vacuum,V.vector (k+1) l (points 0 t τ (planes k y))⟫_ℂ = realValue K l τ y := by
  have hx := (points_spaced (i := 0) ht hτ (planes k y)).positive ht
  rw [vacuum_vector V l _ hx]
  have hc : diffVarSection 2 k (fun j => step 0 (τ j) (planes k y j)) ∈ chart (k+1) := by
    refine ⟨0,fun a b hab => hx.2 ?_⟩
    exact congrArg (fun x : ℝ => x + ((t/2) • axis 0) 0) hab
  unfold realValue points
  rw [Vacuum.chart_translate hd h.invariant l _ hc,gaps_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
