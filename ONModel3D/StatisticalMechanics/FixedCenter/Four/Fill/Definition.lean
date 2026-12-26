module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Pool
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Product
import Mathlib.Tactic

/-! Independent replacement on marked edges in centerstep/stream.md,
(6). Both layers of a fresh center are truncated in a single ball,
which is invariant under rotation between the layers. The leaf
weight acts on entire mesh columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {I : Finset E} {β K R Δ : ℝ} {m : ℕ}

/-- Original sites touching a marked edge. -/
def X (G : Graph N V E) (I : Finset E) := I.image G.u ∪ I.image G.v

def centers (I : Finset E) : Finset (Center E) := I ×ˢ univ

def indices (I : Finset E) : Finset (Index E) := ((I ×ˢ univ) ×ˢ univ) ×ˢ univ

def replace (G : Graph N V E) (I : Finset E) (x y : Base N V E) : Base N V E :=
  ((X G I).piecewise y.1 x.1, (centers I).piecewise y.2 x.2)

/-- All unchanged centers meet the radius cutoff. -/
def Keep (K : ℝ) (I : Finset E) (x : Base N V E) : Prop :=
  ∀ e ∉ I, ∀ l : Bool, ‖x.2 (e,l)‖ ≤ K

def mass (β K : ℝ) := (Normal.gauss β 0).real {z | ‖z‖ ≤ K}

/-- Both complex coordinates of one center lie in a common ball. -/
def InBall (K : ℝ) (C : Center E → ℂ) (e : E) : Prop :=
  ‖C (e,true)‖ ^ 2 + ‖C (e,false)‖ ^ 2 ≤ K ^ 2

def row (β : ℝ) : Measure (Bool → ℂ) := Measure.pi fun _ => Normal.gauss β 0

def ballMass (β K : ℝ) :=
  (row β).real {z | 0 ≤ K ∧ ‖z true‖ ^ 2 + ‖z false‖ ^ 2 ≤ K ^ 2}

def cap (β K : ℝ) (z : Bool → ℂ) : ℝ :=
  if 0 ≤ K ∧ ‖z true‖ ^ 2 + ‖z false‖ ^ 2 ≤ K ^ 2 then (ballMass β K)⁻¹ else 0

def weight (β K : ℝ) (I : Finset E) (C : Center E → ℂ) : ℝ :=
  ∏ e ∈ I, cap β K (fun l => C (e,l))

def replaceWorld (G : Graph N V E) (I : Finset E) (x y : World N V E m) : World N V E m :=
  (replace G I x.1 y.1, fun j => (indices I).piecewise (y.2 j) (x.2 j))

def worldWeight (G : Graph N V E) (Δ K R : ℝ) (I : Finset E) (x : World N V E m) : ℝ :=
  weight G.β K I x.1.2 * Clip.normalized Δ R (indices I) x.2

/-- Per-edge price, including the cost of the eight real noise columns. -/
def cost (β : ℝ) : ℝ :=
  12 * (2 * β + 2 * (4 + 16 * β)) + 2 * |Real.log (mass β (1/2))| + 8

theorem cost_pos (hβ : 0 < β) : 0 < cost β := by unfold cost; positivity

variable [Fintype V] [Fintype E]

def Degree (G : Graph N V E) : Prop :=
  ∀ v, (univ.filter fun e => G.u e = v ∨ G.v e = v).card ≤ 6

def fresh (G : Graph N V E) : Measure (Base N V E) :=
  (prior V N).prod (Measure.pi fun _ : Center E => Normal.gauss G.β 0)

def fill (G : Graph N V E) (K : ℝ) (I : Finset E) :=
  (fresh G).withDensity fun x => ENNReal.ofReal (weight G.β K I x.2)

def freshWorld (G : Graph N V E) (m : ℕ) (Δ : ℝ) :=
  (fresh G).prod (Mesh.law m (Index E) Δ)

def refill (G : Graph N V E) (m : ℕ) (Δ K R : ℝ) (I : Finset E) :=
  (freshWorld G m Δ).withDensity fun x => ENNReal.ofReal (worldWeight G Δ K R I x)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
