module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Gap

/-! At fixed cutoff two, adding a contact chain costs one logarithm per new mark. The radius of the original point has already been charged. -/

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

open Local (radii centers)

theorem first_gap (F : Frame κ) (a : Fin w.1) (n : ℕ) (h : (w.2 a).first ≤ 1/2) :
    gaps (pad w (bottom F.ratio (socket (w.2 a)) n)).2 2 ≤
      gaps w.2 2 + unitVolume * (n * Real.log F.ratio.val + 3) := by
  let q := socket (w.2 a)
  let s := bottom F.ratio q n
  have ht := line_in F.ratio_ge q n
  have hr : 0 < s.2.val := s.2.property
  have hd : q.2.val / s.2.val = F.ratio.val^n := by
    apply (div_eq_iff hr.ne').mpr
    exact ht.radius.trans (mul_comm ..)
  have hb := Local.append a (v := seed s) (δ := q.2.val)
    (fun _ => (radial_zero q.1).trans_le q.2.property.le) le_rfl hr
    (fun _ => le_rfl) ht.le (h.trans (by norm_num))
  rw [hd,Real.log_pow,show (seed s).1 = 1 from rfl,Nat.cast_one,one_mul] at hb
  exact hb

def toll (F : Frame κ) (T : Tuning κ) :=
  ((1+(1+capSize F) : ℕ) : ℝ) * (unitVolume * (Real.log (4/fraction F T) + 3))

theorem last_gap (hf : Fit F) (T : Tuning κ) (b : End F) (q : Flow.Sphere) (n : ℕ)
    (hq : q.2.val ≤ 1/2) (w : Flow.Family) :
    gaps (Flow.join (pad w (bottom F.ratio q n)) (segment F T b q n)).2 2 ≤
      gaps (pad w (bottom F.ratio q n)).2 2 + toll F T := by
  let s := bottom F.ratio q n
  have he := fraction_pos F T
  have hr : 0 < s.2.val := s.2.property
  have hu : fraction F T ≤ 4 := (min_le_left ..).trans (by norm_num : (1:ℝ) ≤ 4)
  have hl : s.2.val ≤ 1/2 := (line_in F.ratio_ge q n).le.trans hq
  have hi := Local.append (w := pad w s) (v := segment F T b q n) (tip w)
    (δ := 4*s.2.val) (fun j => by
      change radius (_ - ((pad w s).2 (tip w)).center) ≤ _
      rw [tip_eq]
      exact (segment_bounds hf T b q n j).1)
    (by change ((pad w s).2 (tip w)).first ≤ _; rw [tip_eq]; exact le_mul_of_one_le_left hr.le (by norm_num))
    (mul_pos he hr) (fun j => (segment_bounds hf T b q n j).2)
    (mul_le_mul_of_nonneg_right hu hr.le) (by linarith only [hl])
  rw [mul_div_mul_right _ _ hr.ne'] at hi
  have hh := Real.log_nonneg ((one_le_div he).mpr hu)
  have hv := unitVolume_pos
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (segment_card hf T b q n)) (by positivity)))

theorem output_gap (h : Margins F T) (hf : Fit F) (b : End F) (n : ℕ)
    (ha : (w.2 a).first ≤ 1/2) :
    gaps (output F T b n (Flow.root w (w.2 a))).2 2 ≤
      gaps w.2 2 + unitVolume * (n * Real.log F.ratio.val + 3) + toll F T := by
  let q := socket (w.2 a)
  let s := bottom F.ratio q n
  let v := segment F T b q n
  have ht : Below F.ratio.val (Flow.root w (w.2 a)).1 w :=
    fun i => ⟨back Differs (w.2 a) w i,Before.refl _ _⟩
  have he := (ht.trans ((old_pad w s F.ratio.val).trans (Below.left _ _ v))).join
    (Below.right _ _ _)
  rw [output_eq h]
  exact (he.gap 2).trans ((last_gap hf T b q n ha w).trans
    (add_le_add (first_gap F a n ha) le_rfl))

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
