module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Depth

/-! A contact correction at a moving center supplies one discounted row at each Taylor order. Their reverse sum is independent of the center. -/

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

open scoped NNReal

variable {d : ℕ} {s : ℝ≥0} {t c : ℝ} {f : ℝ → Table.Map (Index d)}

def bound (F : Frame κ) (T : Tuning κ) (K : ℝ) := K * max 1 (Setup.fee F T 1)

theorem bound_one (F : Frame κ) (T : Tuning κ) (hK : 1 ≤ K) : 1 ≤ bound F T K :=
  one_le_mul_of_one_le_of_one_le hK (le_max_left _ _)

theorem fee_bound (F : Frame κ) (T : Tuning κ) (hK : 1 ≤ K) (n : ℕ) :
    Setup.fee F T (K^(n+1)) ≤ (bound F T K)^(n+1) := by
  have h : Setup.fee F T 1 ≤ (max 1 (Setup.fee F T 1))^(n+1) :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero _))
  rw [bound,mul_pow]
  exact (le_of_eq (by unfold Setup.fee; ring)).trans
    (mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hK) (n+1)))

namespace Setup

def term (p : Setup F T u) (b : End F) (j : Fin d) (hK : 1 ≤ K) (hc : 1 ≤ c)
    (e : Series f K s t) (X : Finset Site) (r : ℝ) (η : Wide) (n : ℕ) :
    Local.Row F u r X ((bound F T K)^(n+1)) :=
  ((p.correction b j η (e.z n) (e.bound n) X r).enlarge (fee_bound F T hK n)).discount hc

variable (p : Setup F T u) (b : End F) (j : Fin d) (hK : 1 ≤ K) (hc : 1 ≤ c)
    (e : Series f K s t)

theorem translate {x : ℝ} (hx : ‖x‖ < (s:ℝ)) (η : Wide) (w : Fiber F u r X) :
    HasSum (fun n : ℕ => x^n • (p.term b j hK hc e X r η n).run w)
      (((p.correction b j η (f (t+x)) le_rfl X r).discount hc).run w) := by
  have he := (e.sum x hx).mapL ((Local.Row.reduce hc (Local.Row.depth w)).comp
    (p.operator b j η w))
  exact he.congr_fun fun n => by rw [map_smul]; rfl

theorem reverse (ht : ‖t‖ < (s:ℝ)) (η : Wide) (w : Fiber F u r X) :
    HasSum (fun n : ℕ => (-t)^n • (p.term b j hK hc e X r η n).run w)
      (((p.correction b j η (f 0) le_rfl X r).discount hc).run w) := by
  have he := p.translate b j hK hc e (x := -t) (by rwa [norm_neg]) η w
  rwa [add_neg_cancel] at he

end Setup

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
