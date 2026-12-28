module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Cancel

/-! Pull the differentiated constraints back from the letter variables.
Both the Jacobian and the secant are cancelled in the letter ideal
before passing to the magnetic coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Meet FormalMultilinearSeries
open scoped Topology

variable {ι X E U V F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem linear_comp (L : V →L[ℝ] U) (p : FormalMultilinearSeries ℝ E V)
    (v : FormalMultilinearSeries ℝ X E) :
    (L.compFormalMultilinearSeries p).comp v = L.compFormalMultilinearSeries (p.comp v) := by
  funext n
  ext x
  change _ = L ((p.comp v) n x)
  simp only [FormalMultilinearSeries.comp, _root_.sum_apply, compAlongComposition_apply, map_sum]
  rfl

private theorem substitute_eq (p : FormalMultilinearSeries ℝ V F) (a : V)
    (Y : FormalMultilinearSeries ℝ E V) :
    substitute p a Y = (p.changeOrigin (origin Y - a)).comp Y := by
  have he : centered Y = Y.removeZero := by
    funext n
    rcases n with _ | n
    · rfl
    rw [removeZero_of_pos _ (Nat.succ_pos _)]
    exact ite_eq_right (Nat.succ_ne_zero _)
  rw [substitute, he, comp_removeZero]

theorem substitute_comp (p : FormalMultilinearSeries ℝ V F) (a : V)
    (Y : FormalMultilinearSeries ℝ E V) (v : FormalMultilinearSeries ℝ X E) :
    (substitute p a Y).comp v = substitute p a (Y.comp v) := by
  rw [substitute_eq, substitute_eq, origin_comp, comp_assoc]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [CompleteSpace U]
  {l : Filter ι} {w : ι → ℝ} {u : Family ι X X} {g : Family ι E E}
  {φ : Family ι X E} {ψ : Family ι E X} {A : Family ι X (X →L[ℝ] E)}
  {p : Family ι E U} {q : Family ι X U}
  {W : Family ι E (E →L[ℝ] U)} {R : Family ι X (E →L[ℝ] U)}

theorem Reversion.equation (r : Reversion l φ ψ)
    (h : Modulo l w u (fun s => (q s).derivSeries) (R ⋄ (fun s => (φ s).derivSeries)))
    (he : (fun s => (p s).comp (φ s)) =ᶠ[l] q)
    (hr : (fun s => (W s).comp (φ s)) =ᶠ[l] R)
    (hπ : LowerBound l φ) (hp : BoundedCoeff l p) (hW : BoundedCoeff l W) (hg : BoundedCoeff l g)
    (hA : Factor l w (fun s => (g s).comp (φ s)) u A)
    (hs : Modulo l w u A (fun s => (φ s).derivSeries))
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 < w s)
    (hu : Tendsto (fun s => Selection.Path.origin (u s)) l (𝓝 0)) :
    Multiple l w (fun s => (p s).derivSeries - W s) g := by
  let H := fun s => (φ s).derivSeries
  have hH : BoundedCoeff l H := bounded_deriv r.forward
  have h₁ : Close l w (fun s => ((p s).comp (φ s)).derivSeries) (fun s => (q s).derivSeries) :=
    Close.of_eventually (he.mono fun s hq n x => by rw [show (p s).comp (φ s) = _ from hq])
  have h₂ : Close l w R (fun s => (W s).comp (φ s)) :=
    Close.of_eventually (hr.mono fun s hq n x => by rw [show (W s).comp (φ s) = _ from hq])
  have ht := ((derivative_comp p r.center).symm.trans h₁).modulo u
  have ha := (ht.trans h).trans ((h₂.modulo u).before hH)
  have h₀ := hn.mono fun _ h => h.le
  have hnd : Nondegenerate l H :=
    nondegenerate_of_column hπ (Eventually.of_forall fun s => origin_deriv (φ s))
  have hi := hnd.of_modulo hs.symm h₀ hw hu
  have hb := (ha.cancel_right hnd hdim hH).replace (reverse_factor hA hi hdim h₀)
  exact (Modulo.iff_multiple h₀).mp ((r.modulo (bounded_deriv hp) hW hg hw hn).mpr hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
