module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Word

/-! # Projection in an arbitrary separated word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {ρ : E → ι} {m : ℕ}

/-- The marked slot can be moved to the front, even when its label
also occurs in the spectator word. -/
theorem word_linear (hH : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X) (l : Fin m → ι) (i : Fin m)
    {y : Config 2 m} (hy : Function.Injective y) :
    IsLinearMap ℝ (fun x => H m (Function.update l i (ρ x)) y) := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    let e := Equiv.swap (0 : Fin (m+1)) i
    have he : (fun x => H (m+1) (Function.update l i (ρ x)) y) =
        fun x => H (m+1) (Fin.cons (ρ x) (WardFlux.remove i l)) (y ∘ e) := by
      funext x
      rw [← hH.permute hn _ hy e]
      exact congrArg (fun k => H (m+1) k (y ∘ e)) (Magnetic.update_swap l i (ρ x))
    rw [he]
    exact origin_linear hH hn hρ _ (hy.comp e.injective)

/-- A single null slot suffices to annul the whole word. -/
theorem word_null (R : Readings P) (hH : PointSource.Joint ν Y H)
    (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    (l : Fin m → ι) (i : Fin m) {y : Config 2 m} (hy : Function.Injective y)
    {x : E} (hx : x ∈ P.null) :
    H m (Function.update l i (ρ x)) y = 0 := by
  choose p hp using hd
  refine hH.zero_of_null P.free R.twist R.growing hp i ?_ hy
  rw [Function.update_self,PointSource.Null,hρ]
  exact P.mem_null.mp hx

theorem word_project (R : Readings P) (hH : PointSource.Joint ν Y H)
    (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    (l : Fin m → ι) (i : Fin m) {y : Config 2 m} (hy : Function.Injective y) (x : E) :
    H m (Function.update l i (ρ x)) y = H m (Function.update l i (ρ (P.project x))) y := by
  have he := (word_linear hH R.growing hρ l i hy).map_add (x - P.project x) (P.project x)
  simpa only [sub_add_cancel,word_null R hH hd hρ l i hy (P.sub_project x),zero_add] using he

theorem word_head (R : Readings P) (hH : PointSource.Joint ν Y H)
    (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    (l : Fin m → ι) {y : Config 2 (m+1)} (hy : Function.Injective y) (x : E) :
    H (m+1) (Fin.cons (ρ x) l) y = H (m+1) (Fin.cons (ρ (P.project x)) l) y := by
  have he (a : ι) : Function.update (Fin.cons (ρ x) l : Fin (m+1) → ι) 0 a =
      Fin.cons a l := by
    funext i
    cases i using Fin.cases <;> simp
  simpa only [he] using word_project R hH hd hρ (Fin.cons (ρ x) l) 0 hy x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
