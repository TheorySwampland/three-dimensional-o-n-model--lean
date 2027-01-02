module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Paired

/-! The whole-sphere row law gives the reverse differentiation pairing on all normal measures, with the exact spherical price restored on each width transition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

open Shield.Frontier.Letter.Activation.Record.Arc (coeff)
variable {K : Kernel I Z M m} (h : Bound η θ h₀ B K)

abbrev Reading (I Z : Type) (M : Model F) (m : ℕ) :=
  Wide → ℕ → Table.Map (Surface.State I Z M m)

def Scaled (η θ : Wide) (T : Reading I Z M m) : Prop :=
  ∀ a b : Wide, η.val ≤ a.val → a.val ≤ b.val → b.val ≤ θ.val →
    ∀ j x, Surface.charge a x * T a j x = Surface.charge b x * T b j x

def Velocity (η θ : Wide) (K : Kernel I Z M m) (T : Reading I Z M m) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ j x,
    ∑ i ∈ range (j+1), N.eval _ (K a i x) (T a (j-i)) =
      ((j+1:ℕ):ℝ) * T a (j+1) x

variable {T : Reading I Z M m}

theorem scaled {R : Wide → ℝ → Table.Map W}
    {k : Graph → ℝ} {V : ℝ → Activation.Label I Z → Graph → ℝ} {t : ℝ}
    (ht : ∀ a, AnalyticAt ℝ (R a) t)
    (hr : ∀ a : Wide, η.val ≤ a.val → Surface.Reads a (R a) t k V) :
    Scaled η θ (fun a => coeff t (R a)) := by
  intro a b ha hab _ j x
  exact (hr a ha).coefficient (hr b (ha.trans hab)) (ht a) (ht b)
    (w := x) (w' := x) rfl rfl j

theorem scaled_pass (h₁ : η.val < θ.val) (hT : Scaled η θ T)
    (hk : k < n) (j : ℕ) (x : W) :
    loss h₁ n k x * T (Start.width h₁ n (k+1)) j x = T (Start.width h₁ n k) j x := by
  have he : (Start.width h₁ n (k+1)).val ≤ (Start.width h₁ n k).val :=
    (width_step h₁ hk).trans_le (sub_le_self _ (div_nonneg
      (sub_nonneg.mpr h₁.le) (Nat.cast_nonneg _)))
  apply mul_left_cancel₀ (Surface.charge_pos (Start.width h₁ n k) x).ne'
  rw [← mul_assoc,loss_price h₁ hk]
  exact hT _ _ (width_lower ..) he (width_upper ..) j x

namespace Bound

def evaluate (T : Reading I Z M m) (n k j : ℕ) : N W →ₗ[ℝ] ℝ where
  toFun μ := N.eval _ μ (T (Start.width h.room (max n h₀) k) j)
  map_add' := fun _ _ => by rw [map_add]; rfl
  map_smul' := fun _ _ => by rw [map_smul]; rfl

theorem paired (hT : Scaled η θ T) (hv : Velocity η θ K T) (n : ℕ) :
    (h.operation n).Paired n (h.evaluate T n) where
  relax := by
    intro k hk j μ
    have hl := hk.trans_le (le_max_left n h₀)
    change N.eval _ (pass h.room (max n h₀) k μ) _ = N.eval _ μ _
    rw [pass,N.eval_push]
    apply congrArg (N.eval _ μ)
    refine Table.ext fun x => ?_
    rw [N.pull_apply,id_eq]
    exact scaled_pass h.room hT hl j x
  insert := by
    intro k hk j μ
    have hl := hk.trans_le (le_max_left n h₀)
    let a := Start.width h.room (max n h₀) (k+1)
    let b := Start.width h.room (max n h₀) k
    let J := h.channel (le_max_right n h₀) hl
    change (∑ i ∈ range (j+1), N.eval _ ((h.operation n).insert k i μ) (T a (j-i))) =
      ((j+1:ℕ):ℝ) * N.eval _ μ (T b (j+1))
    simp only [operation,dite_eq_left hl,Channel.push_eval]
    rw [← map_sum,← smul_eq_mul (((j+1:ℕ):ℝ)) (N.eval _ μ (T b (j+1))),← map_smul]
    apply congrArg (N.eval _ μ)
    refine Table.ext fun x => ?_
    change Table.eval x (∑ i ∈ range (j+1), (J i).testTable (T a (j-i))) =
      Table.eval x (((j+1:ℕ):ℝ) • T b (j+1))
    rw [map_sum,map_smul]
    let d := loss h.room (max n h₀) k x
    change (∑ i ∈ range (j+1), N.eval _ (d • K a i x) (T a (j-i))) =
      ((j+1:ℕ):ℝ) * T b (j+1) x
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    rw [← mul_sum,hv a (width_lower ..) (width_upper ..),mul_left_comm]
    exact congrArg (((j+1:ℕ):ℝ) * ·) (scaled_pass h.room hT hl _ _)

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
