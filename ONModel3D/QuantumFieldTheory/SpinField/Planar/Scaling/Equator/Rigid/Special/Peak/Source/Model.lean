module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Physical
import Mathlib.Tactic.Ring

/-! The coefficient measured on the bare lattice already supplies
the terminal mirror bound. Both limits use a common physical model. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Set Real Stress.Fixed Peak Peak.Curvature Peak.Wall
open Stress.Fixed.Construction.Mesh
open StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Quiet.Profile (Primitive)
open scoped Topology

def AxialLaw (u : Ultrafilter ℕ) (ν : Grid.Law) (N : ℕ → ℕ) (X : ℕ → Observable)
    (U : ℝ) : Prop :=
  ∀ t > 0, ∀ q : ℕ → ℕ, Tendsto (fun n => (q n : ℝ) / N n) u (𝓝 t) →
    Tendsto (fun n => axialProduct ν (X n) (q n)) u (𝓝 (U ^ 2 / (2 * t) ^ 6))

variable {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O : Set Z} {m : Z → ℝ}
    {b : ℝ → ℝ} {t₀ c B : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Grid.Law} {V : ℕ → Fin 3 → Observable} {A : ℕ → Observable}
    {T : Template b} {u : Ultrafilter ℕ}

theorem sampled_axial
    (hν : IsFreeBoundaryState betaChi ν) (h₀ : Current.BoundedTwist)
    (hz : ∀ n, Sample.Valid E (z n)) (hd : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hc : 0 < c) (hB : 0 < B)
    (hp : ∀ᶠ n in atTop, Primitive ν (V n) (exp (z n).j) (atStep E (z n)) c B
      (z n).ν (Sample.size E (z n)) (A n))
    (hV : ∀ n, V n 2 = T.X (z n).j) (hu : (u : Filter ℕ) ≤ atTop)
    (W : Width.Model u (fun n => terminal (z n).j)) :
    ∃ U ≥ 0, AxialLaw u ν (fun n => terminal (z n).j) (stepReading E z A) U ∧
      ∀ ε > 0, ∀ᶠ n in u, Shell.mirror ν (T.X (z n).j) (terminal (z n).j) ≤
        (U / 6 + ε) * Sample.size E (z n) := by
  have ht : Tendsto (fun n => ((z n).j : ℝ)) u atTop :=
    (tendsto_atTop_mono (fun n => (hz n).depth_le) hd).mono_left hu
  have hn := tendsto_terminal.comp ht
  have hx := primitive_price hz hd hv hc hp hB hu
  obtain ⟨x, hl⟩ := hx.label W.evolution W.system h₀ hn
  let w := ‖Width.output W.J W.l W.p 1 x‖
  refine ⟨8 * w, mul_nonneg (by norm_num) (norm_nonneg _), ?_, ?_⟩
  · have hs : ∀ᶠ n in u, WallFilter.Scalar (stepReading E z A n) := by
      filter_upwards [hp.filter_mono hu] with n hi
      exact hi.scalar.smul _
    intro t ht' q hq
    exact hl.axial_product W.evolution.norm hν hn hx hs ht' hq
  · intro ε hε
    rw [show 8 * w / 6 = 4 / 3 * w by ring]
    exact primitive_mirror hν h₀ hz hd hv hc hB hp hV hu hl W.evolution.norm hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
