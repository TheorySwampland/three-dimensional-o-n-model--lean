module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity

/-! At a fixed inside level the lattice separation is half the inner mesh.
The inserted reading uses the exterior norm at a quarter of that mesh.
Its ratio to the peak norm is precisely the recorded inward sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Filter Direction Determinant PhaseDiagram Projection QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Detect (Row)
open Planar.Scaling.Thermal.Heated.Rigid.Truncate (high)
open Synchronous (Reading)
open scoped Topology

def spacing (s n k : ℕ → ℕ) (q : ℕ × ℕ) : ℕ :=
  2 * 2^(n q.2-k q.1) * s q.2

def innerArm (ν : Law) (s n : ℕ → ℕ) (X : ℕ → Reading) (k : ℕ → ℕ) (d : Fin 3)
    (o : Bool) (c : ℝ) (a : Fin 2) (q : ℕ × ℕ) : Reading :=
  arm ν (insertion ν s (fun i => n i-k q.1) X q.2) d (spacing s n k q) o c a

def Inner (β : ℝ) (s n : ℕ → ℕ) (X : ℕ → Reading) (k : ℕ → ℕ) (d : Fin 3)
    (o : Bool) (c : ℝ) : Prop :=
  ∀ᶠ J : ℕ in atTop, ∀ p : ℕ, 128 ≤ p → ∀ a : Fin 2,
    Tendsto (fun q : ℕ × ℕ =>
      high β p (innerArm (XY.freeState β) s n X k d o c a q) (mesh s n q.2 / J) /
        Direction.weight (XY.freeState β) o (spacing s n k q) (mesh s n q.2 / J))
      (atTop.curry atTop) (𝓝 0)

variable {β b c R U : ℝ} {F : ℕ → Frame} {s n k : ℕ → ℕ} {X : ℕ → Reading}
    {x z : Point} {d : Fin 3} {A : ℕ → ℝ} {o : Bool} {m l : Pair} {f h : Triple}
    {ν : Law}

def radius (k : ℕ → ℕ) (j : ℕ) : ℝ := ((2:ℝ) * 2^(k j))⁻¹

theorem twice_spacing (s n k : ℕ → ℕ) (q : ℕ × ℕ) :
    2 * spacing s n k q = mesh s (fun i => n i-k q.1) q.2 := by
  unfold spacing mesh
  ring

theorem distance_eq {q : ℕ × ℕ} (h : k q.1 ≤ n q.2) :
    distance (radius k) (mesh s n) q = spacing s n k q := by
  unfold distance radius
  rw [← mesh_inner s h, ← twice_spacing s n k q]
  push_cast
  rw [show ((2:ℝ) * 2^(k q.1))⁻¹ * (2^(k q.1) * (2 * spacing s n k q)) =
    spacing s n k q by field_simp, Nat.floor_natCast]

theorem insertion_inward {i : ℕ} (hi : 0 < dyadic ν s X i (n i)) (l : ℕ) :
    (Orbit.inward (dyadic ν s X) n l i)⁻¹ • insertion ν s n X i =
      insertion ν s (fun j => n j-l) X i := by
  unfold insertion normalized Orbit.inward
  rw [mesh_D ν s n X,mesh_D ν s _ X,smul_smul,inv_div,div_mul_eq_mul_div,
    mul_inv_cancel₀ hi.ne',one_div]

theorem Inner.small (h : Inner β s n X k d o c)
    (hp : Orbit.Peak (dyadic (XY.freeState β) s X) R n)
    (hi : Orbit.Inside (dyadic (XY.freeState β) s X) n U k A) :
    Small β (mesh s n) (insertion (XY.freeState β) s n X) d (radius k)
      (fun j => Orbit.inward (dyadic (XY.freeState β) s X) n (k j)) o c := by
  filter_upwards [h] with J hJ p hP a
  refine (hJ p hP a).congr' (eventually_curry_iff.mpr (.of_forall fun j => ?_))
  filter_upwards [hp.pos,hi.history j] with i hi' hj
  rw [distance_eq (q := (j,i)) (k := k) (n := n) hj.1,insertion_inward hi']
  rfl

theorem dyadic_fixed [NonGaussian.IsBoundaryPhase β] (hμ : Row β (XY.freeState β))
    (hp : AxialPower β) (hs : Scale β F (mesh s n))
    (hf : Shifted F (mesh s n) s (insertion (XY.freeState β) s n X))
    (hy : Remote β F (mesh s n)) (hk : Limits β F m l f h)
    (hxz : x ≠ z) (hm : DifferentiableAt ℝ (fun u => m u z) x)
    (hl : DifferentiableAt ℝ (fun u => l u z) x)
    (hpeak : Orbit.Peak (dyadic (XY.freeState β) s X) R n)
    (hi : Orbit.Inside (dyadic (XY.freeState β) s X) n U k A)
    (hb : b ≠ c) (h₀ : Inner β s n X k d false c) (h₁ : Inner β s n X k d true b) :
    Fixed m l f h x z (axis d) := by
  have ht : Tendsto (radius k) atTop (𝓝 0) := by
    unfold radius
    simpa only [mul_inv,mul_zero] using hi.radius.const_mul ((2:ℝ)⁻¹)
  exact fixed hμ hp hs hf hy hk hxz hm hl (fun _ => by unfold radius; positivity) ht
    (.of_forall fun j => ⟨hi.positive j,hi.limit j⟩) hb (h₀.small hpeak hi) (h₁.small hpeak hi)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
end
