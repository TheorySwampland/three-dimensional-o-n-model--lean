module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ZeroMagnetization

/-! Imaginary rotations of one internal plane on finite graphs and on
quotients of the cubic lattice, uniform-phase-diagram/center/angle.md and
frequency.md. The table of rotations is attached to oriented edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large

open MeasureTheory Filter LeeYang PhaseDiagram

section Graph

variable {N : ℕ+}

/-- The inner product of the projections to the plane of `i` and `j`. -/
def contact (i j : Fin N) (s t : Spin N) : ℝ := s.val i * t.val i + s.val j * t.val j

/-- The oriented area spanned by the projections to the plane of `i` and `j`. -/
def wedge (i j : Fin N) (s t : Spin N) : ℝ := s.val i * t.val j - s.val j * t.val i

variable {I E : Type*} [Fintype I] [Fintype E] (u v : E → I) (J : E → ℝ) (i j : Fin N)

/-- The current paired with a real table on the oriented edges. -/
def flow (a : E → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ e, J e * a e * wedge i j (σ (u e)) (σ (v e))

/-- The second-order contact term of a table. -/
def cost (a : E → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ e, J e * (a e)^2 * contact i j (σ (u e)) (σ (v e))

/-- The change of the exchange energy when the angle across each edge is
moved by the imaginary amount in the table. -/
def twist (a : E → ℝ) (σ : I → Spin N) : ℂ :=
  ((∑ e, J e * (Real.cosh (a e) - 1) * contact i j (σ (u e)) (σ (v e)) : ℝ) : ℂ) +
    Complex.I * ((∑ e, J e * Real.sinh (a e) * wedge i j (σ (u e)) (σ (v e)) : ℝ) : ℂ)

/-- The twisted partition function divided by the partition function of `H`. -/
def ratio (H : (I → Spin N) → ℝ) (a : E → ℝ) : ℝ :=
  (∫ σ, Complex.exp (twist u v J i j a σ) * (Real.exp (H σ) : ℂ) ∂prior I N).re / partition H

def gain (H : (I → Spin N) → ℝ) (a : E → ℝ) : ℝ := Real.log (ratio u v J i j H a)

/-- The second derivative of the gain at the zero table. -/
def curvature (H : (I → Spin N) → ℝ) (a : E → ℝ) : ℝ :=
  mean H (cost u v J i j a) - mean H (fun σ => (flow u v J i j a σ)^2)

end Graph

section Torus

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

/-- The endpoint of the positive edge in direction `e.2`. -/
def target (p : Site →+ T) (e : T × Fin 3) : T := e.1 + p (Pi.single e.2 1)

def action (β : ℝ) (p : Site →+ T) (σ : T → Spin N) : ℝ := β * torusEnergy p σ

def torusGain (β : ℝ) (p : Site →+ T) (i j : Fin N) (a : T × Fin 3 → ℝ) : ℝ :=
  gain Prod.fst (target p) (fun _ => β) i j (action β p) a

def torusCurvature (β : ℝ) (p : Site →+ T) (i j : Fin N) (a : T × Fin 3 → ℝ) : ℝ :=
  curvature Prod.fst (target p) (fun _ => β) i j (action β p) a

/-- The table on a quotient read from a table on the lattice. It is used for
tables which are constant on the fibres of a surjective quotient map. -/
def descend (p : Site →+ T) (a : Site × Fin 3 → ℝ) (e : T × Fin 3) : ℝ :=
  a (Function.invFun (fun x => p x) e.1, e.2)

/-- Finite quotients of the lattice whose kernels are eventually divisible by
every positive integer. -/
structure Covering where
  Cell : ℕ → Type
  group : ∀ n, AddCommGroup (Cell n)
  finite : ∀ n, Fintype (Cell n)
  map : ∀ n, Site →+ Cell n
  surjective : ∀ n, Function.Surjective (map n)
  fine : ∀ q : ℕ, 0 < q → ∀ᶠ n in atTop, ∀ x, map n x = 0 → ∀ k, (q : ℤ) ∣ x k

attribute [instance] Covering.group Covering.finite

end Torus

section Lattice

variable {N : ℕ+} (β : ℝ) (i j : Fin N)

/-- The current of a finitely supported table in a lattice configuration. -/
def latticeFlow (a : Site × Fin 3 →₀ ℝ) (σ : SpinConfiguration N) : ℝ :=
  a.sum fun e x => β * x * wedge i j (σ e.1) (σ (e.1 + Pi.single e.2 1))

def latticeCost (a : Site × Fin 3 →₀ ℝ) (σ : SpinConfiguration N) : ℝ :=
  a.sum fun e x => β * x^2 * contact i j (σ e.1) (σ (e.1 + Pi.single e.2 1))

/-- The curvature in the isotropic reference state. -/
def latticeCurvature (a : Site × Fin 3 →₀ ℝ) : ℝ :=
  (∫ σ, latticeCost β i j a σ ∂(isotropicState N β).toMeasure) -
    ∫ σ, (latticeFlow β i j a σ)^2 ∂(isotropicState N β).toMeasure

end Lattice

section Prism

variable {N : ℕ+}

/-- The quotient with `n` time steps and a periodic square cross-section. -/
def prismMap (n M : ℕ) : Site →+ ZMod n × ZMod M × ZMod M where
  toFun x := (x 0, x 1, x 2)
  map_zero' := by simp
  map_add' x y := by simp

/-- The unit table in the time direction. -/
def uniform {T : Type*} (e : T × Fin 3) : ℝ := if e.2 = 0 then 1 else 0

/-- A normalized time-independent wave whose two transverse frequencies are `π/q`. -/
def wave (n M q : ℕ) (e : (ZMod n × ZMod M × ZMod M) × Fin 3) : ℝ :=
  if e.2 = 0 then
    2 * Real.cos (Real.pi * e.1.2.1.val / q) * Real.cos (Real.pi * e.1.2.2.val / q)
  else 0

variable (β : ℝ) (i j : Fin N)

/-- Twice the pressure increase per site of a constant table, divided by its square. -/
def prismGain (n M : ℕ) [NeZero n] [NeZero M] (t : ℝ) : ℝ :=
  2 * torusGain β (prismMap n M) i j (fun e => t * uniform e) / (t^2 * (n * M^2))

/-- The curvature per site of the wave. -/
def stiffness (n M q : ℕ) [NeZero n] [NeZero M] : ℝ :=
  torusCurvature β (prismMap n M) i j (wave n M q) / (n * M^2)

/-- The limit of the pressure increase as the number of time steps grows. -/
def rate (M : ℕ) [NeZero M] (t : ℝ) : ℝ :=
  limsup (fun n : ℕ => prismGain β i j (n + 1) M t) atTop

/-- Side lengths divisible by every positive integer from some index on. -/
def side (k : ℕ) : ℕ := 2 * k.factorial

instance (k : ℕ) : NeZero (side k) :=
  ⟨Nat.mul_ne_zero two_ne_zero k.factorial_ne_zero⟩

end Prism

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large
end
