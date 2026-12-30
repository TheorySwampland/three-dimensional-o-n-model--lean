module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Sample

/-! The matrix element of a physical table is the limit of a single expectation
of two magnetic words and the table, without any plane projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical MeasureTheory Filter StatisticalMechanics Metric NonGaussian
open Axis.Purity.Insert (Grid Plays box_band lift limit_inner wall_below)
open Equator.Loop.Time.Light.Plane (count nested_le)
open Planar.Recovery.Plane (Realization project)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Planar.Recovery.Plane.Sheet.Mirror (reflection)
open Selection.Network.Mobius (Table)
open scoped InnerProductSpace Topology

variable {m n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (g : Grid hν U t)

def depth (t : ℕ → ℝ) (a : ℝ) (i : ℕ) := 2 * count t a i

def bra (t : ℕ → ℝ) (z : ℂ) (i : ℕ) (σ : SpinConfiguration 2) :=
  shift (step t (-z) i) (reflection 0 0 σ)

def ket (t : ℕ → ℝ) (z : ℂ) (a b : ℝ) (i : ℕ) (σ : SpinConfiguration 2) :=
  shift (step t (-z) i) (shift (lift (depth t a i + depth t b i)) σ)

def input (l : Fin m → Fin 2) (f : Fin m → RealTest) (i : ℕ) (σ : SpinConfiguration 2) : ℝ :=
  ∏ j, sample g i σ (tests l f j)

def meshIntegral (l : Fin m → Fin 2) (f : Fin m → RealTest)
    (k : Fin n → Fin 2) (q : Fin n → RealTest) (Z : Table) (z : ℂ) (a b : ℝ) (i : ℕ) : ℝ :=
  ∫ σ, input g l f i (bra t z i σ) *
    (g.read g.cell Z i (shift (lift (depth t a i)) σ) * input g k q i (ket t z a b i σ)) ∂ν.toMeasure

variable (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π X (sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))

local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)

theorem mesh_limit (l : Fin m → Fin 2) {f : Fin m → RealTest}
    (hc : ∀ j, HasCompactSupport ⇑(f j)) (hp : ∀ j x, x ∈ tsupport ⇑(f j) → 0 < x 0)
    (k : Fin n → Fin 2) {q : Fin n → RealTest}
    (hd : ∀ j, HasCompactSupport ⇑(q j)) (hq : ∀ j x, x ∈ tsupport ⇑(q j) → 0 < x 0)
    {u v : Lp ℂ 2 g.Q.toMeasure} (hu : ⇑u =ᵐ[g.Q.toMeasure] evaluate (tests l f))
    (hv : ⇑v =ᵐ[g.Q.toMeasure] evaluate (tests k q))
    {Z : Table} {δ a b : ℝ} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a) (hb : 16*δ < b) (z : ℂ) :
    Tendsto (fun i => (meshIntegral g l f k q Z z a b i : ℂ)) U
      (𝓝 ⟪R₀ (0,-z) (J₀ (project g.Q u)), g.op hW g.cell Z a b (R₀ (0,-z) (J₀ (project g.Q v)))⟫_ℂ) := by
  obtain ⟨ξ, hξ, eξ⟩ := shifted_lift g hW r hn (-z) l hc hp hu
  obtain ⟨η, hη, eη⟩ := shifted_lift g hW r hn (-z) k hd hq hv
  refine (limit_inner hν hW g.tends (g.tame g.follows_cell hδ hZ ha hb) hξ hη).congr' ?_
  filter_upwards [g.inside g.follows_cell hδ hZ, wall_below g.tends hδ ha, wall_below g.tends hδ hb]
    with i hi ha' hb'
  have hs := Plays.sandwich hν (g.bounded g.cell Z i) (hi.mono fun _ h => box_band h)
    (show ⌊δ * Real.exp (t i)⌋₊ ≤ 2 * count t a i by omega)
    (show ⌊δ * Real.exp (t i)⌋₊ ≤ 2 * count t b i by omega)
  rw [eξ, eη, Grid.row, plays_inner hν hs (reading_future g l hc hp (-z) i)
      (reading_future g k hd hq (-z) i) (reading_bound g l hc (-z) i) (reading_bound g k hd (-z) i),
    meshIntegral, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [reading, evaluate, input, depth, bra, ket, Function.comp_apply,
    Complex.ofReal_mul, Complex.conj_ofReal, Complex.star_def]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
