module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Edit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Point

/-! A bounded signed contact row for any single point or template coefficient of the bordered equation. -/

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

def factor (η : Wide) (T : Tuning κ) (b : End F) (n m : ℕ) (c : Rooted → ℝ)
    (w : Fiber F u r X) :=
  c (entry m w.val) * Slot.price F η.val (result T b n m w).2.val / Slot.price F η.val w.val

theorem measurable_factor (η : Wide) (T : Tuning κ) (b : End F) (n m : ℕ)
    {c : Rooted → ℝ} (hc : Measurable c) :
    Measurable (fun w : Fiber F u r X => factor η T b n m c w) :=
  ((hc.comp ((measurable_entry m).comp measurable_subtypeVal)).mul
    ((Slot.measurable_price ..).comp
      (measurable_subtypeVal.comp (measurable_result T b n m).snd))).div
    ((Slot.measurable_price ..).comp measurable_subtypeVal)

namespace Setup

def point (p : Setup F T u) (b : End F) (n : ℕ) (η : Wide)
    (c : Rooted → ℝ) (hc : Measurable c) (hK : 0 ≤ K)
    (h : ∀ x, |c x| ≤ K * (F.ratio.val^3)^n) (X : Finset Site) (r : ℝ) :
    PointRow F u r X (K * cost F (width F) (allowance F T) * (1/4)^n) where
  run m w := factor η T b n m c w • N.dirac (result T b n m w)
  test m f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]
    exact (measurable_factor η T b n m hc).mul
      ((Table.measurable f).comp (measurable_result T b n m))
  nonneg := mul_nonneg (mul_nonneg hK (cost_pos ..).le) (by positivity)
  bound m w hm := by
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (N.norm_dirac_le _)).trans ?_
    rw [factor,abs_div,abs_mul,abs_of_pos (Slot.price_pos ..),abs_of_pos (Slot.price_pos ..),
      div_le_iff₀ (Slot.price_pos ..)]
    exact p.change_price b n w hm η (h _) hK
  located m w hm _ _ hw f hf := by
    have hs := p.support b n w hm hw
    rw [map_smul,_root_.smul_apply,N.eval_dirac,
      hf _ hs.1 (hs.2.2.enlarge le_rfl (Finset.subset_insert ..)),smul_zero]

end Setup

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
