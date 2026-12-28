module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-! Spatial continuity of all fixed signed magnetic words in the
heated law, on configurations of distinct points. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open QFTInfra.Foundation (Config)
open Stress (position)
open Stress.Fixed.Construction (isOpen_injective_config)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t : ℝ} {T : ℕ → ℝ} {P Q : FieldLaw 2} {m : ℕ}

namespace Component

theorem limit_continuousAt (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop) (ht : 0 ≤ t)
    (l : Fin m → Fin 2) {y : Config 2 m} (hy : Function.Injective y) :
    ContinuousAt (limit P l) y := by
  let a (i : ℕ) := reciprocal (u i) (h.pos i)
  let rep (x : Config 2 m) (i : ℕ) := Collision.cell (a i) ∘ x
  have ha := vanishing_reciprocal h.strict h.pos
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono
    fun _ hi => Length.in_band hi
  have hr (x : Config 2 m) :
      Tendsto (fun i => position (a i) ∘ rep x i) atTop (𝓝 x) :=
    Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  have hl (x : Config 2 m) (hx : Function.Injective x) :=
    moving hν hS hp hb ha h.heated l hx (x := rep x) (hr x)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := near hν hS hp hb ha l hy (x := rep y) (hr y) (half_pos hε)
  have ho : ∀ᶠ x in 𝓝 y, Function.Injective x := (isOpen_injective_config m).mem_nhds hy
  filter_upwards [ho,Metric.ball_mem_nhds y hδ] with x hx hx'
  refine lt_of_le_of_lt (le_of_tendsto ((hl x hx).dist (hl y hy)) ?_) (half_lt_self hε)
  filter_upwards [hd,((hr x).dist tendsto_const_nhds).eventually_le_const
    (show dist x y < δ from hx')] with i hi hi'
  rw [Real.dist_eq]
  exact hi _ fun j => (dist_le_pi_dist _ _ j).trans hi'

end Component

namespace Sign

theorem cosine_continuousAt (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop) (ht : 0 ≤ t)
    (l : Fin m → Bool) {y : Config 2 m} (hy : Function.Injective y) :
    ContinuousAt (cosine P l) y := by
  exact tendsto_finsetSum _ fun i _ =>
    (Component.limit_continuousAt hν hS hp h hT ht i hy).tendsto.const_mul (coefficient l i)

theorem product_continuousAt (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop) (ht : 0 ≤ t)
    (l : Fin m → Bool) {y : Config 2 (m+2)} (hy : Function.Injective y) :
    ContinuousAt (product P l) y :=
  ((cosine_continuousAt hν hS hp h hT ht (append true l) hy).add
    (cosine_continuousAt hν hS hp h hT ht (append false l) hy)).div_const 2

end Sign

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
