module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Tower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic

/-! The torus with one pendant spin at every lattice spin. The pendants carry
the field along `a` and the easy plane of `a` and `b`. At zero field and zero
anisotropy the lattice spins have their isotropic periodic law. Readings of the
pendant projections outside the plane are the records of the estimate in
center/triangular.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge

section Pendant

/-- The lattice spin `inl x` and its pendant `inr x`. -/
abbrev Vertex (T : Type) := T ⊕ T

/-- The lattice edges followed by the pendant edges. -/
abbrev Bond (T : Type) := (T × Fin 3) ⊕ T

variable {N : ℕ+} {T : Type}

def source : Bond T → Vertex T := Sum.elim (fun e => .inl e.1) .inl

def sink [AddCommGroup T] (p : Site →+ T) : Bond T → Vertex T :=
  Sum.elim (fun e => .inl (Large.target p e)) .inr

def strength (β : ℝ) : Bond T → ℝ := Sum.elim (fun _ => β) fun _ => 1

/-- The field acts on the pendants only. -/
def load (h : ℝ) : Vertex T → ℝ := Sum.elim (fun _ => 0) fun _ => h

/-- The squared length of the projection to the plane of `a` and `b`. -/
def planar (a b : Fin N) (s : Spin N) : ℝ := s.val a ^ 2 + s.val b ^ 2

variable [AddCommGroup T] [Fintype T]

def pendantAction (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (σ : Vertex T → Spin N) : ℝ :=
  exchange source (sink p) (strength β) σ + h * ∑ x, (σ (.inr x)).val a +
    s * ∑ x, planar a b (σ (.inr x))

/-- The sum of the squares of one coordinate over the pendants. -/
def square (c : Fin N) (σ : Vertex T → Spin N) : ℝ := ∑ x, (σ (.inr x)).val c ^ 2

end Pendant

section Dyadic

variable {N : ℕ+} (β : ℝ) (a b c : Fin N) (k : ℕ) (s h : ℝ)

/-- The action on the dyadic torus of side `2^(k+2)`. -/
def dyadicAction : (Vertex (DyadicTorus k) → Spin N) → ℝ :=
  pendantAction β (dyadicProjection k) a b s h

/-- The magnetization of a pendant. -/
def level : ℝ := mean (dyadicAction β a b k s h) fun σ => (σ (.inr 0)).val a

/-- The planar excess of a pendant over twice the square of an outer coordinate. -/
def excess : ℝ :=
  mean (dyadicAction β a b k s h) fun σ => planar a b (σ (.inr 0)) - 2 * (σ (.inr 0)).val c ^ 2

/-- The variance per site of the total square of an outer coordinate. -/
def spread : ℝ :=
  covariance (dyadicAction β a b k s h) (square c) (square c) / Fintype.card (DyadicTorus k)

end Dyadic

section Look

variable {I : Type} [DecidableEq I] {N : ℕ+} {a b : Fin N} (hab : a ≠ b)

/-- Keep the projections outside the plane at the sites of `S`. Their angles in
the plane and all other spins are taken from the last two arguments. -/
def graft (S : Finset I) (σ η : I → Spin N) (x : I → Circle) (i : I) : Spin N :=
  if i ∈ S then joinSpin hab (spinProj a b (σ i), x i) else η i

variable [Fintype I]

/-- The conditional mean of `F`, given the outer projections at the sites of `S`. -/
def look (H F : (I → Spin N) → ℝ) (S : Finset I) (σ : I → Spin N) : ℝ :=
  (∫ q, F (graft hab S σ q.1 q.2) * Real.exp (H (graft hab S σ q.1 q.2))
      ∂(prior I N).prod (XY.product I)) /
    ∫ q, Real.exp (H (graft hab S σ q.1 q.2)) ∂(prior I N).prod (XY.product I)

/-- A set of sites which is known from the outer projections at its own sites. -/
def Adapted (a b : Fin N) (R : (I → Spin N) → Finset I) : Prop :=
  ∀ σ τ : I → Spin N, (∀ i ∈ R σ, spinProj a b (σ i) = spinProj a b (τ i)) → R τ = R σ

end Look

section Sweep

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] {a b : Fin N} (hab : a ≠ b)

/-- The weight of a family of independent coins. -/
def coin (p : ℝ) (ω : T → Bool) : ℝ := ∏ x, if ω x then p else 1 - p

/-- The pendants whose coin is `true`. -/
def chosen (ω : T → Bool) : Finset (Vertex T) :=
  (Finset.univ.filter fun x => ω x = true).map ⟨Sum.inr, Sum.inr_injective⟩

/-- The pendants are visited in a fixed order. A visited pendant is read when its
predicted magnetization is at least `l` and its coin is `true`. -/
def visited (H : (Vertex T → Spin N) → ℝ) (e : Fin (Fintype.card T) ≃ T) (l : ℝ) (ω : T → Bool)
    (σ : Vertex T → Spin N) : ℕ → Finset (Vertex T)
  | 0 => ∅
  | n + 1 =>
    let R := visited H e l ω σ n
    if hn : n < Fintype.card T then
      if l ≤ look hab H (fun η => (η (.inr (e ⟨n, hn⟩))).val a) R σ ∧ ω (e ⟨n, hn⟩) = true then
        insert (.inr (e ⟨n, hn⟩)) R
      else R
    else R

/-- The cost of one visit. Here `x` and `d` are the predictions of `X` and `X Y` at the
visited pendant. -/
def cost (h p l x d : ℝ) : ℝ :=
  if l ≤ x then 1 / (p * x ^ 2) + d ^ 2 / (h * x) + 1 / p else x / h

end Sweep

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate
end
