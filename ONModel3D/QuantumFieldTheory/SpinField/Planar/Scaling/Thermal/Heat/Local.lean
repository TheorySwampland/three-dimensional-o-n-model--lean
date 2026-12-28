module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Inserted

/-! The explicit hierarchy of local neutral responses. Index `N`
allows at most `N` local dipoles in a fixed ball, any configuration
above the separation cutoff, and an outer dipole in a fixed annulus.
The hierarchies for different exponents use the same positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Filter
open Critical.Interaction (radius)
open QFTInfra.Foundation (Config)
open Reheat (profile)

/-- The first two slots form the external dipole. The other slots
are the local table enumerated as opposite-charge pairs. -/
structure Arrangement (N : ℕ) (s : ℝ) where
  pairs : ℕ
  size : pairs ≤ N
  x : Config 2 (2*pairs+2)
  d : Fin (2*pairs+2) → ℝ
  factors : Component.Distances x d
  left : d 0 = 1
  right : d 1 = 1
  localBall : ∀ i, radius (Sign.tail x i) ≤ N+1
  cutoff : ∀ i, s ^ (-(N : ℝ)) ≤ d i
  first : radius (x 0) ∈ Set.Icc (s/(N+1)) (s*(N+1))
  second : radius (x 1) ∈ Set.Icc (s/(N+1)) (s*(N+1))
  gap : radius (x 0 - x 1) ∈ Set.Icc (s/(N+1)) (s*(N+1))

variable {N : ℕ} {s : ℝ}

def Arrangement.response (a : Arrangement N s) (P : FieldLaw 2) (Δ : ℝ) : ℝ :=
  (∏ i, Sign.tail a.d i ^ Δ) *
    (Sign.product P (Sign.neutral a.pairs) a.x / profile P (radius (a.x 0 - a.x 1)) -
      Sign.cosine P (Sign.neutral a.pairs) (Sign.tail a.x))

def localClass (P : FieldLaw 2) (Δ : ℝ) (N : ℕ) (s : ℝ) : Set ℝ :=
  Set.range fun a : Arrangement N s => a.response P Δ

/-- Both columns have at most `2*N+2` legs, with coefficient mass at
most the number of component labelings of the full table. -/
theorem localClass_columns (P : FieldLaw 2) (Δ : ℝ) (N : ℕ) :
    Columns P Δ (localClass P Δ N) := by
  refine ⟨2*N+2, 2^(2*N+2), N+1, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with s hs v hv
  obtain ⟨a,rfl⟩ := hv
  have hn : 2*a.pairs+2 ≤ 2*N+2 := by have := a.size; omega
  obtain ⟨hx,hy⟩ := Sign.expansions (P := P) (Δ := Δ) (Sign.neutral a.pairs) a.x a.d
    a.factors a.left a.right hn
  have hp : 0 < radius (a.x 0 - a.x 1) :=
    (div_pos hs (by positivity : 0 < (N:ℝ)+1)).trans_le a.gap.1
  refine ⟨_,_,radius (a.x 0 - a.x 1) / s,hx,hy,div_pos hp hs,
    (div_le_iff₀' hs).mpr a.gap.2,?_⟩
  change a.response P Δ = _
  rw [mul_div_cancel₀ _ hs.ne', Arrangement.response, mul_sub, mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
