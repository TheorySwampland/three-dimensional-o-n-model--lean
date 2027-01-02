module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Operation

/-! Changing width leaves the excess price times its coefficient unchanged. This is the compatibility needed to differentiate a cloud-weighted observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology

variable {κ I Z α : Type} [Fintype α] {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
    (q : α → Atlas.Space) (d : α → ℝ)

local notation "W" => Surface.State I Z M m

def Scaled (η θ : Wide) (T : Reading I Z M m) : Prop :=
  ∀ a b : Wide, η.val ≤ a.val → a.val ≤ b.val → b.val ≤ θ.val →
    ∀ j x, price M q d (1/(m:ℝ)) a x.2.val * T a j x =
      price M q d (1/(m:ℝ)) b x.2.val * T b j x

variable {K : Kernel I Z M m} {T : Reading I Z M m}

theorem scaled (hd : ∀ i, 0 < d i) {R : Wide → ℝ → Table.Map W}
    {f : Graph → ℝ} {V : ℝ → Activation.Label I Z → Graph → ℝ} {t : ℝ}
    (ht : ∀ a, AnalyticAt ℝ (R a) t)
    (hr : ∀ a : Wide, η.val ≤ a.val → Surface.Reads a (R a) t f V) :
    Scaled q d η θ (fun a => coeff t (reprice q d hd (le_refl a.val) ∘ R a)) := by
  intro a b ha hab hb j x
  rw [reprice_coeff q d hd (le_refl a.val) (ht a),reprice_coeff q d hd (le_refl b.val) (ht b)]
  exact Global.scaled ht hr _ _ ha hab hb j x

variable {q d}

omit [Fintype α] in
theorem scaled_pass (h₁ : η.val < θ.val) (hT : Scaled q d η θ T)
    (hk : k < n) (j : ℕ) (x : W) :
    debit q d h₁ n x * T (Start.width h₁ n (k+1)) j x = T (Start.width h₁ n k) j x := by
  have he : (Start.width h₁ n (k+1)).val ≤ (Start.width h₁ n k).val :=
    (width_step h₁ hk).trans_le (sub_le_self _ (div_nonneg
      (sub_nonneg.mpr h₁.le) (Nat.cast_nonneg _)))
  apply mul_left_cancel₀ (price_pos M q d (1/(m:ℝ)) (Start.width h₁ n k) x.2.val).ne'
  rw [← mul_assoc,debit_price q d h₁ hk]
  exact hT _ _ (width_lower ..) he (width_upper ..) j x

namespace Bound

variable (h : Bound q d η θ h₀ B K) (hd : ∀ i, 0 < d i)

def evaluate (T : Reading I Z M m) (n k j : ℕ) : N W →ₗ[ℝ] ℝ where
  toFun μ := N.eval _ μ (T (Start.width h.room (max n h₀) k) j)
  map_add' := fun _ _ => by rw [map_add]; rfl
  map_smul' := fun _ _ => by rw [map_smul]; rfl

theorem paired (hT : Scaled q d η θ T) (hv : Velocity η θ K T) (n : ℕ) :
    (h.operation hd n).Paired n (h.evaluate T n) where
  relax := by
    intro k hk j μ
    have hl := hk.trans_le (le_max_left n h₀)
    change N.eval _ (pass q d hd h.room (max n h₀) μ) _ = N.eval _ μ _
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
    let J := h.channel hd (le_max_right n h₀) hl
    change (∑ i ∈ range (j+1), N.eval _ ((h.operation hd n).insert k i μ) (T a (j-i))) =
      ((j+1:ℕ):ℝ) * N.eval _ μ (T b (j+1))
    simp only [operation,dite_eq_left hl,Channel.push_eval]
    rw [← map_sum,← smul_eq_mul (((j+1:ℕ):ℝ)) (N.eval _ μ (T b (j+1))),← map_smul]
    apply congrArg (N.eval _ μ)
    refine Table.ext fun x => ?_
    change Table.eval x (∑ i ∈ range (j+1), (J i).testTable (T a (j-i))) =
      Table.eval x (((j+1:ℕ):ℝ) • T b (j+1))
    rw [map_sum,map_smul]
    let z := debit q d h.room (max n h₀) x
    change (∑ i ∈ range (j+1), N.eval _ (z • K a i x) (T a (j-i))) =
      ((j+1:ℕ):ℝ) * T b (j+1) x
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    rw [← mul_sum,hv a (width_lower ..) (width_upper ..),mul_left_comm]
    exact congrArg (((j+1:ℕ):ℝ) * ·) (scaled_pass h.room hT hl _ _)

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background
end
