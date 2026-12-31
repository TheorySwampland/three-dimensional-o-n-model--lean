module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Transfer
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Inner
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Recentre

/-! Use the peak's inner radii and its normalization on the actual cubic
mesh. Round the positive vector once, then reverse it before translating.
Rounding the negative vector separately could place it one site farther. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter PhaseDiagram.Decay
open Tensor (corner point)
open Chain (node node_limit corner_add point_neg)
open Determinant (Frame)

variable {N n k : ℕ → ℕ} {D : ℕ → ℕ → ℝ} {U c : ℝ} {A : ℕ → ℝ}

def Shift.dyadic (N : ℕ → ℕ) (D : ℕ → ℕ → ℝ) (n k : ℕ → ℕ) (A : ℕ → ℝ)
    (x z e : Point) (c : ℝ) : Shift where
  u := fun _ => x
  w := fun _ => z
  v := fun j i => node (N i) (((2:ℝ)^k j)⁻¹ • e)
  r := fun j => ((2:ℝ)^k j)⁻¹
  a := fun j => Orbit.inward D n (k j)
  A := A
  c := c

theorem Shift.approaches_dyadic (hN : Tendsto N atTop atTop) (hi : Orbit.Inside D n U k A)
    (x z e : Point) (hc : 0 < c) :
    (dyadic N D n k A x z e c).Approaches x z e :=
  ⟨tendsto_const_nhds,tendsto_const_nhds,.of_forall fun _ => (node_limit _).comp hN,
    fun _ => inv_pos.mpr (pow_pos zero_lt_two _),hi.radius,
    .of_forall fun j => ⟨hi.positive j,hi.limit j⟩,hc⟩

theorem corner_axis (R : ℕ) (r : ℝ) (d : Fin 3) :
    corner R (r • axis d) = Pi.single d ⌊r * R⌋ := by
  funext j
  by_cases hj : j = d
  · subst j
    simp [corner, axis, mul_comm]
  simp [corner, axis, hj]

/-- Both close sites are reflected about the actual lattice centre. -/
theorem signed_sites {F : Frame} {R : ℕ} (hr : 1 ≤ R) (hs : F.site = corner R)
    (x : Point) (r : ℝ) (d : Fin 3) :
    F.site (x + node R (r • axis d)) = F.site x + Pi.single d ⌊r * R⌋ ∧
    F.site (x - node R (r • axis d)) = F.site x - Pi.single d ⌊r * R⌋ := by
  rw [hs,node,corner_axis,corner_add hr,sub_eq_add_neg,← point_neg,corner_add hr,
    sub_eq_add_neg,add_comm _ (corner R x),add_comm _ (corner R x)]
  exact ⟨rfl,rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
