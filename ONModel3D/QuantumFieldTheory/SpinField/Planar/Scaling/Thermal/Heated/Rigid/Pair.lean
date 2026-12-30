module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Square

/-! Readings on two disjoint windows. A charge in either window
may be replaced by the two parts of its product with a cosine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Stress Stress.Fixed
open Detect (Row)
open Heat (cosine)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)

variable {β C N A B : ℝ} {ν : Collision.State} {r R : ℕ} {x y u v : Site}
    {l : Observable → ℝ} {p q : Charge Site}

/-- Both copies have the same pair of window centers. -/
def Windows (R r : ℕ) (u v : Site) : Prop :=
  Inside R R ![u,v] (fun _ => 2*r+1)

theorem ProductBound.two (hc : ProductBound C) (hC : 1 ≤ C) (hν : Row β ν)
    (hR : 0 < R) (hN : 0 ≤ N) (hl : Reader β R l) (hb : Bounded β l R N)
    (hw : Windows R r u v) (hp : Local p (2*r+1)) (hq : Local q (2*r+1))
    (ha : size β p (2*r+1) ≤ A) (hd : size β q (2*r+1) ≤ B) :
    |l (cosine (shifted u p * shifted v q))| ≤ N * C^2 * A * B := by
  have h := hc.apply hC hν hR hN hl hb hw ![p,q]
    (fun i => by fin_cases i; exact hp; exact hq) ![A,B]
    (fun i => by fin_cases i; exact ha; exact hd)
  rw [Fin.prod_univ_two,Fin.prod_univ_two] at h
  exact h.trans_eq (by change N * (C*A*(C*B)) = _; ring)

theorem Reader.cosines (hl : Reader β R l) (p q : Charge Site) :
    l (fun σ => cosine p σ * cosine q σ) =
      (l (cosine (p*q)) + l (cosine (p/q)))/2 := by
  let X : Observable := cosine (p*q)
  let Y : Observable := cosine (p/q)
  have hx : Continuous X := (cosine _).continuous
  have hy : Continuous Y := (cosine _).continuous
  have he : (fun σ => cosine p σ * cosine q σ) = (2:ℝ)⁻¹ • (X + Y) := by
    funext σ
    rw [cosine_mul,div_eq_inv_mul]
    rfl
  rw [he,hl.smul _ _ (hx.add hy),hl.add _ _ hx hy,div_eq_inv_mul]

theorem size_evaluation (hβ : 0 ≤ β) (hx : x ∈ box r) :
    size β (evaluation x) (2*r+1) ≤ reach β r := by
  let X : ↥(box (2*r+1-1)) := ⟨x,Cut.box_subset (by omega) hx⟩
  have hs := (size_aligned (q := evaluation x) (Q := evaluation X) hβ (fun _ => rfl)).trans_eq
    (Dose.arm_charge β X).symm
  change size β (evaluation x) (2*r+1) ≤ Dose.arm β (box (2*r+1-1)) x at hs
  rw [Nat.add_sub_cancel] at hs
  exact hs.trans (arm_local hβ hx)

theorem reach_le_one (β : ℝ) (r : ℕ) : reach β r ≤ 1 := by
  let x : ↥(box (r-1)) := ⟨0,mem_box_norm.mpr (by simp)⟩
  change Dose.arm β (box (r-1)) x.val ≤ _
  rw [Dose.arm_charge]
  let μ := plusLaw β (box (r-1))
  have h : readings μ (observe (chargeTest (evaluation x) 1)) = readCharge μ (evaluation x.val) := by
    apply integral_congr_ae
    filter_upwards with σ
    change re (point (σ x.val) * 1) = re (point (σ x.val))
    rw [mul_one]
  rw [h]
  exact (le_abs_self _).trans (NonGaussian.Bridge.Arm.abs_readCharge_le ..)

def dipole (x y : Site) : Charge Site := evaluation x / evaluation y

theorem shifted_dipole (u x y : Site) : shifted u (dipole x y) = dipole (u+x) (u+y) := rfl

theorem shifted_split (u v x y : Site) :
    shifted u (evaluation x) * shifted v (evaluation y)⁻¹ = dipole (u+x) (v+y) := rfl

theorem dipole_local (hx : x ∈ box r) (hy : y ∈ box r) : Local (dipole x y) (2*r+1) :=
  ((local_spin hx).div (local_spin hy)).mono (by omega)

theorem ProductBound.dipole (hc : ProductBound C) (hC : 1 ≤ C) (hν : Row β ν)
    (hR : 0 < R) (hN : 0 ≤ N) (hl : Reader β R l) (hb : Bounded β l R N)
    (hw : Windows R r u v) (hx : x ∈ box r) (hy : y ∈ box r) :
    |l (cosine (Rigid.dipole (u+x) (v+y)))| ≤ N * C^2 * reach β r ^ 2 := by
  have ht : size β (evaluation y)⁻¹ (2*r+1) ≤ reach β r := by
    rw [size_inv]
    exact size_evaluation hν.pos.le hy
  rw [← shifted_split,sq (reach β r),← mul_assoc _ (reach β r)]
  exact hc.two hC hν hR hN hl hb hw ((local_spin hx).mono (by omega))
    ((local_spin hy).inv.mono (by omega)) (size_evaluation hν.pos.le hx) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
