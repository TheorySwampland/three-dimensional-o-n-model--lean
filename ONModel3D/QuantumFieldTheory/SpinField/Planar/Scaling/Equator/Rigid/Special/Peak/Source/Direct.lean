module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Removal
import Mathlib.Tactic.Linarith

/-! The coefficient entering the exchange integral is determined
by the bare axial products. The terminal inequality therefore uses
the very same coefficient as the curvature response. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Set Stress.Fixed Peak Peak.Curvature Peak.Wall
open Stress.Fixed.Construction.Mesh
open StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Quiet.Profile.Primitive (Family Control)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ γ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Grid.Law} {V : ℝ → Fin 3 → Observable} {A : ℝ → ℝ → ℝ → Observable}
    {T : Template b} {g : Control} {u : Ultrafilter ℕ} {w : Cutoff}

theorem AxialLaw.square {X : ℕ → Observable} {N : ℕ → ℕ} {U U' : ℝ}
    (h : AxialLaw u ν N X U) (h' : AxialLaw u ν N X U') (hn : Tendsto N u atTop) :
    U ^ 2 = U' ^ 2 := by
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hq := radius_limit hn ht
  have he := tendsto_nhds_unique (h _ ht _ hq) (h' _ ht _ hq)
  norm_num at he
  exact he

theorem step_limit_of_exchange
    (hν : IsFreeBoundaryState betaChi ν)
    (h : Family g ν Y O' V b t₀ E.β τ A) (hO : O ⊆ O') (hV : ∀ t, V t 2 = T.X t)
    (hz : ∀ n, Sample.Valid E (z n)) (hd : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop)
    (W : Width.Model u (fun n => terminal (z n).j))
    (G : Identity E w γ) {P : PairField} {D : ℝ → Point 2 → ℝ} {d U : ℝ}
    (hU : AxialLaw u ν (fun n => terminal (z n).j) (stepReading E z (atVisit A z)) U)
    (hp : SphericalPair (constantKernel P) D d U)
    (hr : Reflects P d) (ha : Approximates u (fun n => G.quotient (z n)) P d) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (U B d : ℝ) (I : ℝ → ℝ),
      9 * B ^ 2 ≤ 18 * U ^ 2 ∧ Pairing I d U ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0, Tendsto (fun n => G.quotient (z (k n)) t s)
        atTop (𝓝 (Peak.Curvature.response I d s))) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, Shell.mirror ν (T.X (z (k n)).j) (terminal (z (k n)).j) ≤
        (B + ε) * Sample.size E (z (k n)) := by
  have ht : Tendsto (fun n => ((z n).j : ℝ)) u atTop :=
    (tendsto_atTop_mono (fun n => (hz n).depth_le) hd).mono_left hu
  obtain ⟨U', _, hU', hb⟩ := visit_axial hν Current.bounded_twist h hO hV hz hd hv hu W
  have he := hU.square hU' (tendsto_terminal.comp ht)
  obtain ⟨k, hk, hl, hm⟩ := (ha.moving hr hp).extract hu (fun n => (hz n).size_pos) hb
  refine ⟨k, hk, U, U' / 6, d, _, ?_, hp.pairing, hl, hm⟩
  rw [he]
  linarith only [sq_nonneg U']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
