module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Phase
import Mathlib.Tactic.Abel

/-! A signed shift on the right is a true integer power. After the identity part is removed, the residual shift factors through the period defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network Resolve
open Chart.Phase (along geometric)
open scoped Topology _root_.Ring

variable {D E G X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Op" => G →L[ℝ] G
local notation "Col" => G →L[ℝ] E
local notation "Act" => E →L[ℝ] E
local notation "View" => D →L[ℝ] G
local notation "History" => Both (D →L[ℝ] E)
variable {M : G →L[ℝ] G} {γ : ℝ}

section

variable {R : Type*} [Ring R] {x : R}

theorem along_power (u : Rˣ) (n : ℤ) : along (u:R) n = ↑(u^n) := by
  cases n with
  | ofNat n =>
    change (u:R)^n = ↑(u^(n:ℤ))
    rw [zpow_natCast,Units.val_pow_eq_pow_val]
  | negSucc n =>
    rw [along,_root_.Ring.inverse_unit,zpow_negSucc,← inv_pow,Units.val_pow_eq_pow_val]

theorem along_add (hu : IsUnit x) (n m : ℤ) :
    along x (n+m) = along x m * along x n := by
  obtain ⟨u,rfl⟩ := hu
  rw [along_power,along_power,along_power,← Units.val_mul,← zpow_add,add_comm]

end

theorem step (h : IsUnit (1+M)) (m : ℤ) (y : G) :
    along (1+M) m y = y + geometric (1+M) m (M y) := by
  rw [Chart.Phase.along_eq h,add_sub_cancel_left]
  rfl

variable {B K : E →L[ℝ] E} {P Z : ℕ → E →L[ℝ] E} {p z : ℕ → ℤ} {Y L rhs : G →L[ℝ] E}

theorem signed (hM : IsUnit (1+M))
    (hs : ∀ y, HasSum (fun j => P j y - Z j y) (B y - K y))
    (hd : ∀ x, HasSum (fun j => P j (Y (geometric (1+M) (p j) x)) -
      Z j (Y (geometric (1+M) (z j) x))) (L x))
    (he : ∀ x, K (Y x) - L (M x) = rhs x)
    (n : ℤ) (x : G) {u v : E}
    (hp : HasSum (fun j => P j (Y (along (1+M) (n+p j) x))) u)
    (hz : HasSum (fun j => Z j (Y (along (1+M) (n+z j) x))) v) :
    B (Y (along (1+M) n x)) - u + v = rhs (along (1+M) n x) := by
  let y := along (1+M) n x
  have h : u-v = B (Y y) - K (Y y) + L (M y) := by
    refine (hp.sub hz).unique (((hs (Y y)).add (hd (M y))).congr_fun fun j => ?_)
    rw [along_add hM n,along_add hM n,mul_apply_eq_comp,mul_apply_eq_comp,
      step hM (p j),step hM (z j),map_add,map_add,map_add,map_add]
    unfold y
    abel
  change B (Y y) - u + v = rhs y
  rw [show B (Y y) - u + v = B (Y y) - (u-v) by abel,h,← he]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
