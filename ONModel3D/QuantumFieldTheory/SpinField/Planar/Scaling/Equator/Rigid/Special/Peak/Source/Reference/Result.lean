module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Physical
import Mathlib.Tactic.Linarith

/-! The measured logarithmic drift is independent of the moving
length. The coefficient uses one scalar profile at the unit
length and the same linear correction for all insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology
open Peak Peak.Curvature Peak.Wall
open Equator.Quiet.Profile.Primitive (Control Family)
open Mesh.Grid (Law)
open Source.Lattice (frame Window)

structure Calibration (u : Ultrafilter ℕ) (F : ℕ → Frame) (a : ℕ → ℝ) (φ : ℝ → ℝ) : Prop where
  coefficient : ∀ s : ℝ, ∀ v : ℕ → ℝ, Tendsto v u (𝓝 s) → ∀ ε > (0:ℝ),
    ∀ᶠ r in atTop, ∀ᶠ i in u,
      dist ((F i).coefficient (exp (-r)) (v i) / a i) (φ r + s * shiftValue φ 1) < ε
  derivative : ∀ s : ℝ, ∀ v : ℕ → ℝ, Tendsto v u (𝓝 s) →
    Tendsto (fun i => speed (F i) (a i) (v i)) u (𝓝 (shiftValue φ 1))

theorem calibration {u : Ultrafilter ℕ} {F : ℕ → Frame} {L a : ℕ → ℝ} {φ : ℝ → ℝ}
    (hw : Ward u F L a) (hb : TraceBound u F L a) (ha : ∀ᶠ i in u, 0 < a i)
    (hν : ∀ᶠ i in u, IsFreeBoundaryState betaChi (F i).ν)
    (ho : Observed u F L a φ) (hu : (u : Filter ℕ) ≤ atTop) :
    Calibration u F a φ := by
  refine ⟨?_, fun _ _ hv => moving_speed hw hb ha hν ho hu hv⟩
  intro s v hv ε he
  have ht := moving_increment hw hb ha hν ho hv
  rw [linear hw hb ha hν ho hu s] at ht
  filter_upwards [coefficient_close hw ha ho 0 (half_pos he)] with r hr
  filter_upwards [hr, Metric.tendsto_nhds.mp ht _ (half_pos he)] with i hi hj
  rw [add_zero] at hi
  rw [← coefficient_delta _ _ (exp (-r))] at hj
  have hl := (dist_add_add_le ..).trans_lt (add_lt_add hi hj)
  rwa [add_sub_cancel, add_halves] at hl

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Law} {V : ℝ → Fin 3 → Observable} {X : ℝ → ℝ → ℝ → Observable}
    {g : Control} {u : Ultrafilter ℕ} {d : ℝ}

theorem sampled (hν : IsFreeBoundaryState betaChi ν)
    (hf : Family g ν Y O' V b t₀ E.β τ X) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop)
    (A : Mixed.Table u ν (fun i => (z i).j) (stepReading E z (atVisit X z)))
    (w : ℕ → Window) (hd : d ∈ Ioc (0:ℝ) g.c)
    (G : Axis.Purity.Insert.Grid hν u (fun i => (z i).j))
    (hP : G.Q ∈ primaryLaws ν G.F G.p)
    (hs : Mixed.Single A (Equator.Law.dimension G.p G.Q))
    (hw : Ward u (frame ν V X z w) (outer E z d) (Sample.size E ∘ z)) :
    Calibration u (frame ν V X z w) (Sample.size E ∘ z) (profile A) :=
  calibration hw (physical_bound hν hf hO hz ht hv hu A w hd)
    (.of_forall fun i => (hz i).size_pos) (.of_forall fun _ => hν)
    (observed hν hf hO hz ht hv hu A w hd (calibrates A G hP hs)) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
