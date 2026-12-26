module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Test
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Drift

/-! The local record of one subdivided edge comprises one complex center
per plane and one path for each endpoint and plane. The two Boolean
indices label the side (true for the source) and the plane (true for
the tilted plane), respectively. See response/trace.md (3)–(6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

abbrev Arm := Bool × Bool
abbrev Sample (m : ℕ) := (Bool → ℂ) × (Arm → Fin m → ℂ)

def law (β : ℝ) (m : ℕ) (Δ : ℝ) : Measure (Sample m) :=
  (Measure.pi fun _ : Bool => Normal.gauss β 0).prod
    (Measure.pi fun _ : Arm => Polar.law m Δ 0)

instance (β : ℝ) (m : ℕ) (Δ : ℝ) : IsProbabilityMeasure (law β m Δ) := by
  unfold law
  infer_instance

def read (e : E) (z : Path N V E m) : Sample m :=
  (fun p => z.1.2 (e,p), fun i => z.2 ((e,i.1),i.2))

def scale (i : Arm) (r : ℝ) (k : Arm) := if k = i then r else 1

def bound (β : ℝ) (x : Sample m) :=
  Real.exp (2 * β * Real.cosh 1 +
    ∑ i : Arm, Real.exp 2 * ‖x.1 i.2‖ * ‖Polar.last (x.2 i)‖)

def angle (a : ℝ) (i : Arm) := if i.1 && i.2 then a else 0

def spin (G : Graph N V E) (p : Bool) (y : Spin N) :=
  if p then coord G.a G.b y else coord G.c G.d y

def coupling (G : Graph N V E) (a : ℝ) (x : Sample m) (i : Arm) (y : Spin N) :=
  Normal.dot (-(angle a i)) (x.1 i.2 * Polar.last (x.2 i)) (spin G i.2 y)

def extra (G : Graph N V E) (t : E → ℝ) (e : E) (L : Arm → ℝ) (z : Path N V E m) :=
  ∏ i : Arm, Complex.exp (((L i - 1 : ℝ) : ℂ) *
    coupling G (t e) (read e z) i (z.1.1 (Leaf.corner G.u G.v (e,i.1))))

def weight [Fintype E] (G : Graph N V E) (t : E → ℝ) (e : E) (L : Arm → ℝ) (z : Path N V E m) :=
  G.boost t z * extra G t e L z

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
