module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Trajectory

/-! At the initial integer of the visit, the scalar chosen for the
whole step has the needed price at the moving rate of the sample. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Set Real Stress.Fixed Peak Peak.Curvature Peak.Wall
open Stress.Fixed.Construction.Mesh
open StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Primitive (Family Control)
open scoped Topology

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Grid.Law} {V : ℝ → Fin 3 → Observable} {A : ℝ → ℝ → ℝ → Observable}
    {T : Template b} {g : Control} {u : Ultrafilter ℕ}

def atVisit (A : ℝ → ℝ → ℝ → Observable) (z : ℕ → Sample) (n : ℕ) : Observable :=
  A (z n).L (z n).R (z n).j

theorem visit_primitive
    (h : Family g ν Y O' V b t₀ E.β τ A) (hO : O ⊆ O')
    (hz : ∀ n, Sample.Valid E (z n)) (hd : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Primitive ν (V (z n).j) (exp (z n).j) (atStep E (z n)) g.c g.cost
      (z n).ν (Sample.size E (z n)) (atVisit A z n) := by
  filter_upwards [hd.eventually_ge_atTop τ, hd.eventually_ge_atTop (g.span / g.c),
    hv.eventually_le_const g.rate] with n hτ hg hr
  have hl := hτ.trans (min_le_left _ _)
  obtain ⟨hl', hu⟩ := le_min_iff.mp (le_min_iff.mp hg).2
  exact h.primitive _ _ hl (fun s hs => hO ((hz n).2.2.2.2 s hs)) _ hl'
    (hu.trans (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ _)) _)) _ ⟨(hz n).1.1, hr⟩

theorem visit_axial
    (hν : IsFreeBoundaryState betaChi ν) (h₀ : Current.BoundedTwist)
    (h : Family g ν Y O' V b t₀ E.β τ A) (hO : O ⊆ O') (hV : ∀ t, V t 2 = T.X t)
    (hz : ∀ n, Sample.Valid E (z n)) (hd : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop)
    (W : Width.Model u (fun n => terminal (z n).j)) :
    ∃ U ≥ 0, AxialLaw u ν (fun n => terminal (z n).j) (stepReading E z (atVisit A z)) U ∧
      ∀ ε > 0, ∀ᶠ n in u, Shell.mirror ν (T.X (z n).j) (terminal (z n).j) ≤
        (U / 6 + ε) * Sample.size E (z n) :=
  sampled_axial hν h₀ hz hd hv g.rate g.cost_pos (visit_primitive h hO hz hd hv)
    (fun n => hV (z n).j) hu W

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
