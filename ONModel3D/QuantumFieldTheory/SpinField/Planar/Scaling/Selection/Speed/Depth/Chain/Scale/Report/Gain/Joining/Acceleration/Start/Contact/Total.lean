module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Recenter

/-! The sum of all signed correction rows still has a common radius. Its reverse evaluation is the sum of the base readings. -/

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

open Filter
open scoped NNReal Topology

variable {d : ℕ} {s : ℝ≥0} {t c : ℝ}

variable {f : Key F d → ℝ → Table.Map (Index d)}

def rate (F : Frame κ) (T : Tuning κ) (K : ℝ) (d : ℕ) :=
  (1 + Fintype.card (Key F d) : ℝ) * bound F T K

theorem rate_one (F : Frame κ) (T : Tuning κ) (hK : 1 ≤ K) (d : ℕ) :
    1 ≤ rate F T K d :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (bound_one F T hK)

theorem rate_sum (F : Frame κ) (T : Tuning κ) (hK : 1 ≤ K) (d n : ℕ) :
    (∑ _ : Key F d, (bound F T K)^(n+1)) ≤ (rate F T K d)^(n+1) := by
  rw [rate,mul_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.succ_ne_zero _)))
    (pow_nonneg (zero_le_one.trans (bound_one F T hK)) _)

namespace Plan

variable (e : Plan F f K t) (p : Setup F T u) (hc : 1 ≤ c)

def rows (e : Plan F f K t) (p : Setup F T u) (hc : 1 ≤ c)
    (r : ℝ) (X : Finset Site) (a : Wide) (n : ℕ) :
    Local.Row F u r X ((rate F T K d)^(n+1)) :=
  (Local.Row.total (fun i : Key F d =>
    p.term i.1 i.2 e.one hc (e.series i) X r a n)).enlarge (rate_sum F T e.one d n)

theorem rows_run (a : Wide) (n : ℕ) (w : Fiber F u r X) :
    (e.rows p hc r X a n).run w =
      ∑ i : Key F d, (p.term i.1 i.2 e.one hc (e.series i) X r a n).run w :=
  tsum_fintype _

theorem reverse (a : Wide) (w : Fiber F u r X) :
    HasSum (fun n : ℕ => (-t)^n • (e.rows p hc r X a n).run w)
      (∑ i : Key F d, ((p.correction i.1 i.2 a (f i 0) le_rfl X r).discount hc).run w) := by
  have h := hasSum_sum (s := Finset.univ) fun i _ =>
    p.reverse i.1 i.2 e.one hc (e.series i) (e.small i) a w
  exact h.congr_fun fun n => by rw [rows_run,Finset.smul_sum]

end Plan

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
