module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Ratio

/-! For a one-step history the two Gaussian costs recover the given
single-time radial cost, including every density normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

variable (G : Graph N V E)

theorem supported_single {p : Profile N V E} (hp : Positive p) : Supported (single p) :=
  ⟨hp.1, fun i _ => hp.2 i⟩

theorem terminal_single (p : Profile N V E) (l : Bool) :
    terminal G (single p) l = fun i => G.α p l i * p.2 (i,l) := by
  ext i
  simp [terminal, single, Polar.last, Graph.α]

theorem rate_single (s : ℝ) (p : Profile N V E) (l : Bool) :
    rate s (single p) l = fun a => p.2 (a.1,l) / s := by
  funext a
  rcases a with ⟨i,j⟩
  rw [Subsingleton.elim j 0]
  simp [rate, single, Polar.rate, Polar.prev]

def cost (s : ℝ) (p : Profile N V E) (i : Branch E) :=
  (p.2 i ^ 2 + 1) / (2*s) + s * G.α p i.2 i.1 ^ 2 / 2

theorem piece_single (s : ℝ) (p : Profile N V E) (i : Branch E) :
    piece G s (single p) i = (2 * Real.pi * s)⁻¹ * Real.exp (-(cost G s p i)) := by
  simp only [piece, Polar.base, single, Fintype.prod_unique, amplitude, cost, Graph.α]
  have hi : (default : Fin 1) = 0 := rfl
  rw [hi]
  simp only [Polar.prev, Fin.val_zero, ↓reduceDIte, one_pow, Nat.cast_one, one_mul,
    mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem pdf_single (x : ℝ) :
    Normal.pdf G.β 0 (x : ℂ) =
      (2 * Real.pi * G.β)⁻¹ * Real.exp (-(x^2 / (2 * G.β))) := by
  rw [Normal.pdf, sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_div]

variable [Fintype E]

theorem cost_sum (s : ℝ) (p : Profile N V E) :
    (∑ e, G.radialCost s p e) = (∑ e, G.exterior p.1.1 e) +
      (∑ l, -(p.1.2 l ^ 2 / (2*G.β))) + ∑ i, -(cost G s p i) := by
  have h : (∑ i, cost G s p i) =
      ∑ l : Center E, ∑ o : Bool, cost G s p ((l.1,o),l.2) := by
    simp only [Fintype.sum_prod_type]
    exact sum_congr rfl fun e _ => sum_comm
  rw [sum_neg_distrib, sum_neg_distrib, h]
  simp only [Graph.radialCost, sum_sub_distrib, sum_add_distrib, Fintype.sum_prod_type, cost]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
