module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Finite

/-! Weight the stored correction by the compensated multiplier. Direct points have a minus sign, and dual templates have a plus sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

variable {d : ℕ}

def sign : End F → ℝ
  | .inl _ => -1
  | .inr _ => 1

theorem abs_sign (b : End F) : |sign b| = 1 := by
  cases b <;> simp [sign]

def scalar (b : End F) (j : Fin d) (z : Table.Map (Index d)) (n : ℕ) (x : Rooted) :=
  sign b * F.ratio.val^n * z (n,x.2.2,j)

theorem measurable_scalar (b : End F) (j : Fin d) (z : Table.Map (Index d)) (n : ℕ) :
    Measurable (scalar b j z n) :=
  measurable_const.mul ((Table.measurable z).comp
    (measurable_const.prodMk ((measurable_snd.comp measurable_snd).prodMk measurable_const)))

theorem scalar_bound (b : End F) (j : Fin d) (z : Table.Map (Index d))
    (hz : ‖z‖ ≤ K) (n : ℕ) (x : Rooted) :
    |scalar b j z n x| ≤ K * (F.ratio.val^3)^n := by
  have hp : 0 < F.ratio.val := F.ratio.property
  rw [scalar,abs_mul,abs_mul,abs_sign,one_mul,abs_of_pos (pow_pos hp _),mul_comm,
    ← Real.norm_eq_abs]
  exact mul_le_mul ((Table.norm_eval_le z _).trans hz)
    (pow_le_pow_left₀ hp.le (le_self_pow₀ F.ratio_ge (by decide : 3 ≠ 0)) _)
    (pow_pos hp _).le ((norm_nonneg _).trans hz)

namespace Setup

def layer (p : Setup F T u) (b : End F) (j : Fin d) (η : Wide)
    (z : Table.Map (Index d)) (hz : ‖z‖ ≤ K) (X : Finset Site) (r : ℝ) (n : ℕ) : PointRow F u r X
    (K * cost F (width F) (allowance F T) * (1/4)^n) :=
  p.point b n η (scalar b j z n) (measurable_scalar b j z n)
    ((norm_nonneg _).trans hz) (scalar_bound b j z hz n) X r

def fee (F : Frame κ) (T : Tuning κ) (K : ℝ) :=
  K * cost F (width F) (allowance F T) * (1-1/4)⁻¹

theorem sum_fee (F : Frame κ) (T : Tuning κ) (K : ℝ) :
    HasSum (fun n : ℕ => K * cost F (width F) (allowance F T) * (1/4)^n) (fee F T K) :=
  (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left _

def correction (p : Setup F T u) (b : End F) (j : Fin d) (η : Wide)
    (z : Table.Map (Index d)) (hz : ‖z‖ ≤ K) (X : Finset Site) (r : ℝ) : Local.Row F u r X (fee F T K) :=
  Local.Row.sum (fun n => (p.layer b j η z hz X r n).row) (sum_fee F T K)

end Setup

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
