module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Single
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Angle

/-! Split each Gaussian density into two endpoint factors and radial
terms. The indices of a branch are its side and its layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

def source (G : Graph N V E) (q : Base N V E) (i : Branch E) :=
  G.A q.1 (corner G.u G.v i.1) i.2

def center (q : Base N V E) (i : Branch E) := q.2 (i.1.1,i.2)

def align (G : Graph N V E) (q : Base N V E) (i : Branch E) :=
  Real.exp ((center q i * conj (source G q i)).re)

variable [Fintype E]

theorem prod_sides {M : Type*} [CommMonoid M] (f : Branch E → M) :
    (∏ i, f i) = ∏ l : Center E, f ((l.1,true),l.2) * f ((l.1,false),l.2) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  conv_rhs => rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun e _ => by rw [Fintype.prod_bool, prod_mul_distrib]

theorem prod_layers {M : Type*} [CommMonoid M] (f : Branch E → M) :
    (∏ i, f i) = (∏ i, f (i,true)) * ∏ i, f (i,false) := by
  rw [Fintype.prod_prod_type, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => Fintype.prod_bool _

variable (G : Graph N V E)

omit [Fintype E] in
theorem pdf_split (q : Base N V E) (l : Center E) :
    Normal.pdf G.β (G.μ q.1 l) (q.2 l) =
      Normal.pdf G.β 0 (q.2 l) * Real.exp (-(G.β *
        ‖G.A q.1 (G.u l.1) l.2 + G.A q.1 (G.v l.1) l.2‖^2/2)) *
      (align G q ((l.1,true),l.2) * align G q ((l.1,false),l.2)) := by
  have he := Normal.pdf_shift G.pos 0
    (G.A q.1 (G.u l.1) l.2 + G.A q.1 (G.v l.1) l.2) (q.2 l)
  rw [zero_add, sub_zero, map_add, mul_add (q.2 l), Complex.add_re] at he
  rw [Graph.μ, he, align, align, ← Real.exp_add, mul_assoc, ← Real.exp_add,
    sub_eq_add_neg, add_comm]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
