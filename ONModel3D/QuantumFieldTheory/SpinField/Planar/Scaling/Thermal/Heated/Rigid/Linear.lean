module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Pair

/-! The linear coefficient for two dipoles sharing a leg splits into
the change of that leg and a term with a doubled charge. The latter
has the cost of two extra magnetic legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Stress Stress.Fixed
open Detect (Row)
open Heat (cosine)
open Heat.Angle (placement)
open NonGaussian.Bridge.Arm (readCharge)

variable {β C N M : ℝ} {ν : Collision.State} {r R : ℕ} {x y u v z : Site}
    {l : Observable → ℝ} {p q : Charge Site}

def cross (ν : Collision.State) (p a b : Charge Site) : ℝ :=
  readCharge ν a * outer ν p (cosine b) - readCharge ν b * outer ν p (cosine a)

theorem split_placement (hν : Row β ν) (hl : Reader β R (outer ν p)) (a q : Charge Site) :
    2 * placement (readCharge ν) p q 0 a a =
      cross ν p a (a*q) + cross ν p a (a/q) := by
  rw [outer_placement]
  simp only [sub_zero]
  rw [hl.cosines,(expect_reader hν R).cosines]
  simp only [cross,read_cosine]
  ring

theorem ProductBound.doubled (hc : ProductBound C) (hC : 1 ≤ C) (hν : Row β ν)
    (hR : 0 < R) (hN : 0 ≤ N) (hl : Reader β R l) (hb : Bounded β l R N)
    (hw : Windows R r u v) (hx : x ∈ box r) (hy : y ∈ box r) (hz : z ∈ box r) :
    |l (cosine (Rigid.dipole (u+x) (v+z) * Rigid.dipole (u+x) (u+y)))| ≤
      2 * N * C^2 * pairCost β r x y * reach β r ^ 2 := by
  have he : Rigid.dipole (u+x) (v+z) * Rigid.dipole (u+x) (u+y) =
      shifted u (Rigid.dipole x y * evaluation x) * shifted v (evaluation z)⁻¹ := by
    rw [mul_comm,← shifted_split u v x z,← mul_assoc]
    rfl
  have hm : size β (Rigid.dipole x y * evaluation x) (2*r+1) ≤
      2 * pairCost β r x y * reach β r := by
    simpa [Rigid.dipole,Nat.factorial] using mixed_cost (Length.in_band hν.band) hx hy 1
  have ht : size β (evaluation z)⁻¹ (2*r+1) ≤ reach β r := by
    rw [size_inv]
    exact size_evaluation hν.pos.le hz
  rw [he]
  exact (hc.two hC hν hR hN hl hb hw ((dipole_local hx hy).mul ((local_spin hx).mono
    (by omega))) ((local_spin hz).inv.mono (by omega)) hm ht).trans_eq (by ring)

theorem doubled_cross (hc : ProductBound C) (hC : 1 ≤ C) (hν : Row β ν)
    (hR : 0 < R) (hN : 0 ≤ N) (hl : Reader β R (outer ν p)) (hb : Bounded β (outer ν p) R N)
    (hM : 0 ≤ M) (hE : Bounded β (fun X => ∫ σ, X σ ∂ν.toMeasure) R M)
    (hw : Windows R r u v) (hx : x ∈ box r) (hy : y ∈ box r) (hz : z ∈ box r) :
    let a := dipole (u+x) (v+z)
    |cross ν p a (a * dipole (u+x) (u+y))| ≤
      4 * M * C^4 * N * pairCost β r x y * reach β r ^ 4 := by
  intro a
  have hq := pairCost_nonneg (Length.in_band hν.band) r x y
  have he := expect_reader hν R
  have h₁ := hc.dipole hC hν hR hM he hE hw hx hz
  have h₂ := hc.doubled hC hν hR hN hl hb hw hx hy hz
  have h₃ := hc.doubled hC hν hR hM he hE hw hx hy hz
  have h₄ := hc.dipole hC hν hR hN hl hb hw hx hz
  rw [cross]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,read_cosine,read_cosine]
  exact (add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
    (mul_le_mul h₃ h₄ (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem move_one (hc : ProductBound C) (hC : 1 ≤ C) (hν : Row β ν)
    (hR : 0 < R) (hN : 0 ≤ N) (hl : Reader β R (outer ν p)) (hb : Bounded β (outer ν p) R N)
    (hM : 0 ≤ M) (hE : Bounded β (fun X => ∫ σ, X σ ∂ν.toMeasure) R M)
    (hw : Windows R r u v) (hx : x ∈ box r) (hy : y ∈ box r) (hz : z ∈ box r) :
    let a := dipole (u+x) (v+z)
    let q := dipole (u+x) (u+y)
    |cross ν p a (dipole (u+y) (v+z))| ≤
      2 * |placement (readCharge ν) p q 0 a a| +
        4 * M * C^4 * N * pairCost β r x y * reach β r ^ 4 := by
  intro a q
  have he : a/q = dipole (u+y) (v+z) := by
    unfold a q dipole
    rw [div_div_div_cancel_left]
  have h := split_placement hν hl a q
  rw [he,add_comm] at h
  rw [eq_sub_of_add_eq h.symm]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
  exact add_le_add le_rfl (doubled_cross hc hC hν hR hN hl hb hM hE hw hx hy hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
