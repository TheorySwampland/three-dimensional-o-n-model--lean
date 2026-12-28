module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

/-! A signed trial from actual product windows. The linear and
quadratic coefficients use the same cell masses, with the bond
centered by the mean in that very row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

open Critical Collision Filter MeasureTheory Set NonGaussian
open StatisticalMechanics.PhaseDiagram XY
open QFTInfra.Foundation (Point)
open NonGaussian.Bridge.Arm (readCharge)
open Diagonal (Positions)
open scoped Topology

variable {ν : State} {t : ℝ} {u : ℕ → ℕ} {m : ℕ}
    {K : Fin m → Set (Point 2)}

def row (ν : State) (t : ℝ) (k : ℕ) :=
  readCharge (freeState (temperature betaChi (Unit.T ν) k t))

variable (d : Marking ν t u) (j : Fin 3) (T : ℕ → Grid K)
    (l : Fin m → Bool) (a : ℕ → Fin m → Point 2 → ℝ)

def center (n : ℕ) : ℝ := row ν t (u n) (d.bondCharge j n)

def line (n : ℕ) : Position m → ℝ :=
  (T n).signed (row ν t (u n)) (d.word n) (d.bondCharge j n) (center d j n)
    (Unit.p ν (u n))⁻¹ (Sign.charge l) (a n)

def replica (n : ℕ) : Positions (Fin m) → ℝ :=
  (T n).pairedSigned (row ν t (u n)) (d.word n) (d.bondCharge j n) (center d j n)
    (Unit.p ν (u n))⁻¹ (Sign.charge l) (a n)

/-- No assumption on convergence of lattice sums or identity with
integrals is needed. All limits are point readings on the original
realization. -/
def trial {S B w : ℝ} {f : Position m → ℝ} {g : Positions (Fin m) → ℝ}
    (hk : ∀ i, IsCompact (K i))
    (ha : ∀ n i, IntegrableOn (a n i) (K i)) (hs : ∀ n i x, x ∉ K i → a n i x = 0)
    (hl : Moving K (line d j T l a) f)
    (hbound : ∃ Δ' R : ℝ, 0 < Δ' ∧ Δ' < 3/4 ∧ 0 ≤ R ∧
      ∀ᶠ n in atTop, ∀ᵐ z ∂Diagonal.domain (double K),
        |replica d j T l a n z| ≤ R * Diagonal.cost (4*Δ') z)
    (hp : ∀ z, (∀ i, 0 < Diagonal.gap z i) →
      Tendsto (fun n => replica d j T l a n z) atTop (𝓝 (g z)))
    (hsplit : ∃ Δ q M D C : ℝ, 0 < Δ ∧ 4*Δ < q ∧ q < 3 ∧ M+11 ≤ D*(q-4*Δ) ∧
      0 ≤ C ∧ C * (∫ z, Diagonal.envelope q z ∂Diagonal.domain (double K)) ≤ B ∧
      Diagonal.Far (double K) Δ D S w C g ∧ Diagonal.Near (double K) Δ M D S C g) :
    Trial d S B w (∫ x, f x ∂domain K) where
  direction := j
  count n := (T n).n
  charge n := Sign.charge l ∘ (T n).label
  weight n := (T n).coefficient (a n)
  center := center d j
  arity := m
  K := double K
  compact i := (hk i).prod (hk i)
  g := replica d j T l a
  f := g
  linear := by
    have hi (n : ℕ) := (T n).linear_identity (row ν t (u n))
      (d.word n) (d.bondCharge j n) (center d j n) (Unit.p ν (u n))⁻¹
      (Sign.charge l) (ha n) (hs n)
    exact (hl.integral hk (fun n => (hi n).1)).congr fun n => (hi n).2
  square := Eventually.of_forall fun n => ((T n).square_identity (row ν t (u n))
    (d.word n) (d.bondCharge j n) (center d j n) (Unit.p ν (u n))⁻¹
    (Sign.charge l) (ha n) (hs n)).2
  measurable := Eventually.of_forall fun n => ((T n).square_identity (row ν t (u n))
    (d.word n) (d.bondCharge j n) (center d j n) (Unit.p ν (u n))⁻¹
    (Sign.charge l) (ha n) (hs n)).1.aestronglyMeasurable
  lattice := hbound
  separated := hp
  split := hsplit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature
