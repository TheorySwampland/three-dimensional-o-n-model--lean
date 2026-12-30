module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Dominated

/-! The matrix element between projections of two smooth magnetic words.
No clipping is required at the level of the smooth words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Filter MeasureTheory NonGaussian Metric QFTInfra.Foundation
open Selection.Network.Mobius (Table)
open Axis.Purity.Insert (Grid)
open Equator.Loop.Time.Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization project)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation)
open scoped Topology InnerProductSpace

variable {m n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (g : Grid hν U t)

theorem smooth_limit (l : Fin m → Fin 2) {f : Fin m → RealTest} (hf : Admissible f)
    (k : Fin n → Fin 2) {q : Fin n → RealTest} (hq : Admissible q)
    {Z : Table} {δ a b : ℝ} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a) (hb : 16*δ < b) (z : ℂ) :
    let F := fun x : Config 2 (m+n) => (∏ i, Fin.append f q i (x i)) *
      coefficient g.Q m n (Fin.append l k) Z z a b x
    Integrable F ∧ Tendsto (meshIntegral g l f k q Z z a b) atTop (𝓝 (∫ x, F x)) := by
  have hm := g.vanishing.eventually_le_const zero_lt_one
  have hi := integral_limit (F := gridMoment g m n (Fin.append l k) Z z a b)
    (G := coefficient g.Q m n (Fin.append l k) Z z a b) g.vanishing (compact_append hf hq)
    (hm.mono fun _ he => (expansion g l f k q Z z a b he).1)
    (fun _ hx _ hφ _ hy => grid_limit g hf hq _ hδ hZ ha hb z hx hφ hy)
  exact ⟨hi.1, hi.2.congr' (hm.mono fun _ he => (expansion g l f k q Z z a b he).2.symm)⟩

variable (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π X (sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))

local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)

theorem smooth (l : Fin m → Fin 2) {f : Fin m → RealTest} (hf : Admissible f)
    (k : Fin n → Fin 2) {q : Fin n → RealTest} (hq : Admissible q)
    {u v : Lp ℂ 2 g.Q.toMeasure} (hu : ⇑u =ᵐ[g.Q.toMeasure] evaluate (tests l f))
    (hv : ⇑v =ᵐ[g.Q.toMeasure] evaluate (tests k q))
    {Z : Table} {δ a b : ℝ} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a) (hb : 16*δ < b) (z : ℂ) :
    ⟪R₀ (0,-z) (J₀ (project g.Q u)), g.op hW g.cell Z a b (R₀ (0,-z) (J₀ (project g.Q v)))⟫_ℂ =
      ((∫ x : Config 2 (m+n), (∏ i, Fin.append f q i (x i)) *
        coefficient g.Q m n (Fin.append l k) Z z a b x : ℝ) : ℂ) := by
  have h₁ := mesh_limit g hW r hn l hf.compact hf.future k hq.compact hq.future hu hv hδ hZ ha hb z
  have h₂ := (smooth_limit g l hf k hq hδ hZ ha hb z).2
  exact tendsto_nhds_unique h₁ ((Complex.continuous_ofReal.tendsto _).comp (h₂.mono_left g.large))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
