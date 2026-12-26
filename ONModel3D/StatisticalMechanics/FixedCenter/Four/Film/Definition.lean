module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Pose
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Center
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Result

/-! The radial part of the history density and the angular weights
for each of the two observed planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

variable (G : Graph N V E)

def amplitude (r : History N V E m) (i : Branch E) :=
  ‖G.A r.1.1 (corner G.u G.v i.1) i.2‖ * r.1.2 (i.1.1,i.2)

def piece (Δ : ℝ) (r : History N V E m) (i : Branch E) :=
  Polar.base Δ (r.2 i) * Real.exp (-((m:ℝ) * Δ * amplitude G r i ^ 2 / 2))

def terminal (r : History N V E m) (p : Bool) (i : Side E) :=
  ‖G.A r.1.1 (corner G.u G.v i) p‖ * r.1.2 (i.1,p) * Polar.last (r.2 (i,p))
def rate (Δ : ℝ) (r : History N V E m) (p : Bool) (a : Side E × Fin m) :=
  Polar.rate Δ (r.2 (a.1,p)) a.2
def single (p : Profile N V E) : History N V E 1 := (p.1, fun i _ => p.2 i)

variable [Fintype V] [Fintype E]
def table (Δ : ℝ) (r : History N V E m) (p : Bool) (t : E → ℝ) :=
  Large.Plane.tableWeight (Chain.χ G.u G.v)
    (Chain.strength (terminal G r p) (rate Δ r p)) (Chain.bias t)
def total (Δ : ℝ) (r : History N V E m) (p : Bool) (t : E → ℝ) :=
  Chain.Z G.u G.v (terminal G r p) (rate Δ r p) t

def core (r : History N V E m) :=
  Real.exp (∑ e, G.exterior r.1.1 e) / LeeYang.partition G.H *
    ∏ l, Normal.pdf G.β 0 (r.1.2 l : ℂ)

def radial (Δ : ℝ) (r : History N V E m) : ℝ :=
  core G r * ∏ i, piece G Δ r i

theorem radial_pos (hΔ : 0 < Δ) (r : History N V E m) : 0 < radial G Δ r :=
  mul_pos (mul_pos (div_pos (Real.exp_pos _) (LeeYang.partition_pos G.continuous_H))
    (prod_pos fun _ _ => Normal.pdf_pos G.pos _ _))
      (prod_pos fun _ _ => mul_pos (Polar.base_pos hΔ _) (Real.exp_pos _))

omit [Fintype V] [Fintype E] in
theorem terminal_nonneg {r : History N V E m} (hr : Supported r) (p : Bool) :
    0 ≤ terminal G r p := by
  intro i
  refine mul_nonneg (mul_nonneg (norm_nonneg _) (hr.1 _).le) ?_
  unfold Polar.last
  split
  · exact (hr.2 _ _).le
  · exact zero_le_one

omit [Fintype V] [Fintype E] in
theorem rate_nonneg (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r) (p : Bool) :
    0 ≤ rate Δ r p :=
  fun a => Polar.rate_nonneg hΔ.le (fun j => (hr.2 _ j).le) a.2

theorem total_pos (hΔ : 0 < Δ) {r : History N V E m} (hr : Supported r) (p : Bool)
    (t : E → ℝ) : 0 < total G Δ r p t :=
  Chain.Z_pos G.u G.v (terminal_nonneg G hr p) (rate_nonneg hΔ hr p) t

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
