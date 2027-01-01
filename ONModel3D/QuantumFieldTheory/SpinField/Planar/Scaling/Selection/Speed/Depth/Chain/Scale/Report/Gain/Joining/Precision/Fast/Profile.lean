module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same one-step bounds hold at every point inside the fixed
ball. The majorant is independent of the finite chart, including
its terminal depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast

open Finset
open Acceleration.Register (Cluster Packet size output title constant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n d : ℕ} {y : Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}
    {S : Finset (Finset (Finset Site))}

open Acceleration.Cluster (Budget price)
open Translation.Packet (choices)

variable {A E : Finset Site → Type} [∀ X, Fintype (A X)]
    [∀ X, NormedAddCommGroup (E X)]
    {D₀ D₁ : Finset (Finset Site)} {r L Z P K δ : ℝ}
    {f g : ∀ X, A X → E X}

variable {w : ℕ → ℝ} {Dₓ : ℕ → Finset (Finset Site)} {a : ℕ → ∀ X, A X → E X}

theorem profile (hH : 0 ≤ H) (hm : 54*H ≤ width m)
    (hb : Budget (constant m H) C (r/4) q)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hK : 0 ≤ K) (hr : 0 < r) (hu : r ≤ 1)
    (ht : 0 ≤ t) (hδ : δ ≤ (q^6)⁻¹) (hc : charge P L K r * t ≤ δ)
    (hz : ∀ j, 0 ≤ w j) (hw : ∀ j, w j ≤ K*t*r^j)
    (hi : On q (Dₓ 0) (a 0) (P*t))
    (hs : ∀ j, Transfer m H C r L q δ (w j) (Dₓ j) (Dₓ (j+1)) (a j) (a (j+1))) (j : ℕ) :
    On q (Dₓ j) (a j) (charge P L K r * t * r^j) := by
  have hn := charge_nonneg hP hL hK hr
  induction j with
  | zero =>
    rw [pow_zero,mul_one]
    exact hi.mono (mul_le_mul_of_nonneg_right (below hL hK hr) ht)
  | succ j ih =>
    have hd := (mul_le_of_le_one_right (mul_nonneg hn ht)
      (pow_le_one₀ hr.le hu (n := j))).trans hc
    refine ((hs j).next hH hm hb hL (hz j) hδ (by positivity) hd ih).mono ?_
    calc
      _ ≤ r/2 * (charge P L K r * t * r^j) + L*(K*t*r^j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw j) hL)
      _ = (r/2 * charge P L K r + L*K) * (t*r^j) := by ring
      _ ≤ (r * charge P L K r) * (t*r^j) :=
        mul_le_mul_of_nonneg_right (absorb hP hr) (by positivity)
      _ = charge P L K r * t * r^(j+1) := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast
end
