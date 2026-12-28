module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Modulo

/-! Taylor expansion in the displacement. In degree n+2 the last two
copies of the displacement are kept free. The other n copies give the
order estimate needed for a simultaneous realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Meet Series
open scoped Topology

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {w : ι → ℝ}
    {φ : Family ι X E} {u : Family ι X X}

def split (n : ℕ) : (X [×n+1]→L[ℝ] E) →L[ℝ] X →L[ℝ] X [×n]→L[ℝ] E :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => X) E).toContinuousLinearEquiv
    |>.toContinuousLinearMap

def lastTwo : (X [×2]→L[ℝ] E) →L[ℝ] X →L[ℝ] X →L[ℝ] E :=
  let L := (continuousMultilinearCurryFin1 ℝ X E).toContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ X _ _ L).comp (split 1)

def contract (u : Family ι X X) {n : ℕ} (p : Family ι X (X [×n+1]→L[ℝ] E)) :
    Family ι X (X [×n]→L[ℝ] E) :=
  Series.apply (fun t => (split n).compFormalMultilinearSeries (p t)) u

def fold (u : Family ι X X) :
    (n : ℕ) → Family ι X (X [×n+2]→L[ℝ] E) → Family ι X (X →L[ℝ] X →L[ℝ] E)
  | 0, p => fun t => lastTwo.compFormalMultilinearSeries (p t)
  | n+1, p => fold u n (contract u p)

def coefficient (φ : Family ι X E) (u : Family ι X X) (n : ℕ) :
    Family ι X (X →L[ℝ] X →L[ℝ] E) :=
  fold u n fun t => (φ t).changeOriginSeries (n+2)

private theorem apply_linear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {d : ℕ} {p : Family ι X F}
    (hp : Order l w d p) (hu : Order l w 1 u) (hw : Tendsto w l (𝓝 0))
    (L : F →L[ℝ] X →L[ℝ] G) :
    Order l w (d+1) (Series.apply (fun t => L.compFormalMultilinearSeries (p t)) u) :=
  (hp.linear L).product hu hw (ContinuousLinearMap.id ℝ (X →L[ℝ] G))

theorem Order.contract {n d : ℕ} {p : Family ι X (X [×n+1]→L[ℝ] E)}
    (hp : Order l w d p) (hu : Order l w 1 u) (hw : Tendsto w l (𝓝 0)) :
    Order l w (d+1) (Secant.contract u p) :=
  apply_linear (G := X [×n]→L[ℝ] E) hp hu hw (split n)

theorem Order.fold (hu : Order l w 1 u) (hw : Tendsto w l (𝓝 0)) (n : ℕ)
    {p : Family ι X (X [×n+2]→L[ℝ] E)} {d : ℕ} (hp : Order l w d p) :
    Order l w (d+n) (Secant.fold u n p) := by
  induction n generalizing d with
  | zero => exact hp.linear (G := X →L[ℝ] X →L[ℝ] E) lastTwo
  | succ n ih =>
    rw [show d+(n+1) = d+1+n by omega]
    exact ih (hp.contract hu hw)

theorem coefficient_order (hφ : BoundedCoeff l φ) (hu : Order l w 1 u)
    (hw : Tendsto w l (𝓝 0)) (n : ℕ) : Order l w n (coefficient φ u n) := by
  simpa only [zero_add] using! hu.fold hw n (Order.zero (bounded_change hφ (n+2)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
end
