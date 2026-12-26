module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Branch

/-! The tilt changes just the first plane. In increment coordinates
the angular factors are the two finite-mesh partition integrands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

variable (G : Graph N V E)

def tilted (Δ : ℝ) (r : History N V E m) (θ : Frame V E m → Circle) (t : E → ℝ)
    (i : Branch E) :=
  Complex.exp (Normal.dot (-Chain.shift t i.1) (segment G r θ i) (source G (G.film r θ).1 i)) *
    (increment Δ r θ i : ℂ)

theorem tilted_zero (Δ : ℝ) (r : History N V E m) (θ : Frame V E m → Circle) (i : Branch E) :
    tilted G Δ r θ 0 i = (angular G Δ r θ i : ℂ) := by
  have hz : Chain.shift (0 : E → ℝ) i.1 = 0 := by simp [Chain.shift]
  rw [tilted, hz, neg_zero, Normal.dot_zero, angular, Complex.ofReal_mul, Complex.ofReal_exp]

theorem tilted_true (Δ : ℝ) (r : History N V E m) (θ : Frame V E m → Circle) (t : E → ℝ)
    (i : Side E) :
    tilted G Δ r θ t (i,true) = (angular G Δ r θ (i,true) : ℂ) *
      G.factor t (G.film r θ).1 (fun j => Polar.last ((G.film r θ).2 j)) i := by
  let A := source G (G.film r θ).1 (i,true)
  let D := segment G r θ (i,true)
  change Complex.exp (Normal.dot (-Chain.shift t i) D A) * _ =
    _ * Complex.exp (Normal.dot (-Chain.shift t i) D A - Normal.dot 0 D A)
  rw [angular, Complex.ofReal_mul, Complex.ofReal_exp, mul_right_comm, ← Complex.exp_add,
    Normal.dot_zero]
  change _ = Complex.exp (((D * conj A).re : ℂ) +
    (Normal.dot (-Chain.shift t i) D A - ((D * conj A).re : ℂ))) * _
  rw [add_sub_cancel]

variable [Fintype E]

theorem table_eq (Δ : ℝ) (r : History N V E m) (θ : Frame V E m → Circle) (p : Bool)
    (t : E → ℝ) :
    table G Δ r p t (fun j => θ (p,j)) = ∏ i, tilted G Δ r θ t (i,p) := by
  have h := Chain.tableWeight_polar G.u G.v (fun i => ‖G.A r.1.1 (corner G.u G.v i) p‖)
    (fun e => r.1.2 (e,p)) (fun i => r.2 (i,p)) Δ t (fun j => θ (p,j))
  refine h.trans (prod_congr rfl fun i _ => ?_)
  rw [tilted, source, A_film]
  rfl

variable [Fintype V]

theorem factor (hΔ : 0 < Δ) (r : History N V E m) (θ : Frame V E m → Circle) (t : E → ℝ) :
    (G.pathDensity Δ (G.film r θ) : ℂ) * G.boost t (G.film r θ) =
      (radial G Δ r : ℂ) * table G Δ r true t (fun j => θ (true,j)) *
        table G Δ r false 0 (fun j => θ (false,j)) := by
  rw [density G hΔ, prod_layers, Graph.boost, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_prod, Complex.ofReal_prod, table_eq, table_eq]
  simp_rw [tilted_true, tilted_zero]
  rw [prod_mul_distrib]
  ring

omit [Fintype V] in
theorem boost_zero (z : Path N V E m) : G.boost 0 z = 1 := by
  simp [Graph.boost, Graph.factor, Chain.shift]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
