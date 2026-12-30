module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical matrix element of an entry of the time column of the
stress tensor, in Euclidean conventions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Axis.Purity.Insert (Grid Column)
open Axis.Probe (Letter Traces)
open Equator.Loop.Time.Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation)
open scoped Topology InnerProductSpace Matrix

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {m n : ℕ} {L : Fin m → Letter} {B : Fin n → Letter} {s : Fin m → ℝ} {d : Fin n → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (g : Grid hν U t)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {F : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π F (sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {M : MomentFamily 2} {hm : RepresentsMoments g.Q M} {T : Traces hm}

local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)
local notation "H" => Hilbert hν (nested_le U hW) g.tends

theorem element (hs : ∀ i, 0 ≤ s i) (hi : Function.Injective s)
    (ht : ∀ i, 0 ≤ d i) (hj : Function.Injective d) {u v : space g.Q}
    (hu : Radial.Magnetic.Reads T L s u) (hv : Radial.Magnetic.Reads T B d v)
    (X : Column g) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : Fin 3) (z : ℂ) :
    ⟪J₀ u, R₀ (0,z) (X.value hW k a b (R₀ (0,-z) (J₀ v)))⟫_ℂ =
      ((∫ y, wt g.Q L B y * Planar.Stress.WardFlux.entry (G X) (l L B)
        (Y s d a b y) k 0 ![0,z.re,z.im] : ℝ) : ℂ) := by
  let f (A : H →L[ℂ] H) := ⟪J₀ u, R₀ (0,z) (A (R₀ (0,-z) (J₀ v)))⟫_ℂ
  have hf : Continuous f := continuous_const.inner ((R₀ (0,z)).continuous.comp
    (continuous_id.clm_apply continuous_const))
  have h₁ := (hf.tendsto _).comp (X.converges hW k ha hb)
  have h₂ := stress_limit X hs hi ht hj L B ha hb k z
  refine tendsto_nhds_unique (h₁.congr' ?_) ((Complex.continuous_ofReal.tendsto _).comp h₂)
  let δ := min a b / 64
  have hδ : 0 < δ := by unfold δ; positivity
  have h₃ : 32*δ < a := by unfold δ; linarith only [ha, min_le_left a b]
  have h₄ : 32*δ < b := by unfold δ; linarith only [hb, min_le_right a b]
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with e he
  exact table_entry g hW r hn hs hi ht hj hu hv hδ.le (X.clean k he.1 (by linarith only [he.2])) h₃ h₄ z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
