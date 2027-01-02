module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charged

/-! The stationary equation and its period correction determine every branch of the analytic history. No cancellation is required from the period defect itself. -/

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

open Exterior (matched roll unweight)

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1536

theorem unweight_ext (hγ : 0 < γ) {u v : History} (hu : matched u) (hv : matched v)
    (h : ∀ n x, unweight γ n u x = unweight γ n v x) : u = v := by
  refine Exterior.both_ext hu hv fun n => ContinuousLinearMap.ext fun x => ?_
  exact (smul_right_injective _ (inv_ne_zero (Exterior.weight_pos hγ n).ne')) (h n x)

theorem charged_matched {P : Type} [MeasurableSpace P] [CompleteSpace E]
    (hγ : γ ∈ Set.Ioc (0:ℝ) 1) {k : ℕ} (hk : 1/2 < γ^k)
    (out : Bool) (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    {c : ℕ → ℝ} (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (T : Table.Map (P × ℕ)) (u : History) :
    matched (Exterior.charged D γ out k d L c T u) := by
  have hs := Exterior.charged_sum hγ hk out d L hc T u
  have he := (Exterior.sync.hasSum hs).unique
    (hs.congr_fun fun j => Exterior.sync_fixed (Exterior.roll_matched hγ ..))
  rw [← he]
  exact Exterior.sync_matched _

variable {B K : E →L[ℝ] E} {P Z : ℕ → E →L[ℝ] E} {p z : ℕ → ℤ} {Y L rhs : G →L[ℝ] E}

theorem trajectory_action (hγ : γ ∈ Set.Ioc (0:ℝ) 1)
    (hM : IsUnit (1+M)) (hf : IsUnit (Resolve.upper D γ (1+M))) (hb : IsUnit (Resolve.lower D γ (1+M)))
    (R : View) (hs : ∀ y, HasSum (fun j => P j y - Z j y) (B y - K y))
    (hd : ∀ x, HasSum (fun j => P j (Y (geometric (1+M) (p j) x)) -
      Z j (Y (geometric (1+M) (z j) x))) (L x))
    (he : ∀ x, K (Y x) - L (M x) = rhs x)
    {U V : History} (hu : matched U) (hv : matched V)
    (hp : ∀ n x, HasSum (fun j => P j (unweight γ (n+p j)
      (trajectory γ (1+M) Y R) x)) (unweight γ n U x))
    (hz : ∀ n x, HasSum (fun j => Z j (unweight γ (n+z j)
      (trajectory γ (1+M) Y R) x)) (unweight γ n V x)) :
    roll D γ 0 B (trajectory γ (1+M) Y R) - U + V = trajectory γ (1+M) rhs R := by
  refine unweight_ext hγ.1 ?_ (trajectory_matched hγ ..) ?_
  · have hr := Exterior.roll_matched hγ 0 B (trajectory γ (1+M) Y R)
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) hr hu) hv
  intro n x
  have h₀ (a b c : History) :
      unweight γ n (a-b+c) x =
        unweight γ n a x - unweight γ n b x + unweight γ n c x := by
    rw [unweight,map_add,map_sub,_root_.add_apply,_root_.sub_apply,smul_add,smul_sub]
    rfl
  rw [h₀,Exterior.roll_at hγ,add_zero,trajectory_at hγ hM hf hb,trajectory_at hγ hM hf hb]
  exact signed hM hs hd he n (R x)
    ((hp n x).congr_fun fun j => by rw [trajectory_at hγ hM hf hb])
    ((hz n x).congr_fun fun j => by rw [trajectory_at hγ hM hf hb])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
