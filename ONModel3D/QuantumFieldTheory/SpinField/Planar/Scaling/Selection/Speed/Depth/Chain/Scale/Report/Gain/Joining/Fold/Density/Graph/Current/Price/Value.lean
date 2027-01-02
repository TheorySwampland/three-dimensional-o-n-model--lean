module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for the old word, the isolated arm, the joint reading, and the inverse at its inner endpoint. These four estimates suffice for every original template color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price

open Finset Filter Network WordJet
open Network.Flow (Frame Wide Tuning Hulled Sphere)
open Meet.Graph (Entries)
open Exterior.Measured
open Real (exp log)
open scoped Classical Matrix Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {k : ℕ} {A B H Z : ℝ}
variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V) {p : Hulled} {m : ℕ}
    {u f : Flow.Family → Direction} {G M : Matrix κ κ Direction}

structure Readings {κ : Type} (F : Frame κ) (k : ℕ) (Z H : ℝ) (p : Hulled) (m : ℕ)
    (u f : Flow.Family → Direction) : Prop where
  old : Comparison k Z H (u p.1) (f p.1)
  limb : ∀ b, Comparison k Z H (u (Limb.Match.inside F p.2 m b)) (f (Limb.Match.inside F p.2 m b))
  joined : ∀ b, Comparison k Z H (u (Flow.join p.1 (Limb.Match.inside F p.2 m b)))
    (f (Flow.join p.1 (Limb.Match.inside F p.2 m b)))

def spread :=
  ∑ i, ∑ c, |s.spread (c,i)|

def price (m : ℕ) (H : ℝ) :=
  spread s * (F.ratio.val^(3*(m+1)) *
    (Fintype.card κ * (3 * (Cost.weight F * (H + 3*H*H)) * H)))

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem limb (h : Readings F k Z H p m u f) (hz : Z ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ a c, Comparison k Z H (G a c) (M a c)) (c : κ) :
    Comparison k Z (F.ratio.val^(3*(m+1)) *
      (Fintype.card κ * (3 * (Cost.weight F * (H + 3*H*H)) * H)))
      (Limb.grow F u (fun _ => G) p.1 p.2 m c) (Limb.grow F f (fun _ => M) p.1 p.2 m c) := by
  have hH := h.old.nonneg
  unfold Limb.grow
  have hsum (a : κ) :
      Comparison k Z (3 * (Cost.weight F * (H + 3*H*H)) * H)
        ((∑ b, PowerSeries.C (F.ends.right a b) *
          (u (Flow.join p.1 (Limb.Match.inside F p.2 m b)) -
            u p.1 * u (Limb.Match.inside F p.2 m b))) * G a c)
        ((∑ b, PowerSeries.C (F.ends.right a b) *
          (f (Flow.join p.1 (Limb.Match.inside F p.2 m b)) -
            f p.1 * f (Limb.Match.inside F p.2 m b))) * M a c) := by
    have hd := Comparison.sum fun b =>
      ((h.joined b).sub (h.old.mul (h.limb b) hz)).scale (F.ends.right a b)
    rw [← Finset.sum_mul] at hd
    exact (hd.mono hz.1 (mul_le_mul_of_nonneg_right (Cost.right F a) (by positivity))).mul
      (he a c) hz
  have hc := (Comparison.sum hsum).scale (F.ratio.val^(3*(m+1)))
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,abs_of_pos (pow_pos F.ratio.property _)] at hc
  exact hc

theorem value (h : Readings F k Z H p m u f) (hz : Z ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ a c, Comparison k Z H (G a c) (M a c)) (i : ι) :
    Comparison k Z (price s m H) (Insert.value s u G p m i) (Insert.value s f M p m i) := by
  have ht := Comparison.sum fun c => (limb h hz he c).scale (s.spread (c,i))
  rw [← Finset.sum_mul] at ht
  have hH := h.old.nonneg
  have hF := zero_le_one.trans (Cost.one F)
  have hR := F.ratio.property
  have hv : (∑ c, |s.spread (c,i)|) ≤ spread s :=
    Finset.single_le_sum (f := fun b => ∑ j, |s.spread (j,b)|) (fun _ _ => by positivity)
      (mem_univ i)
  exact ht.mono hz.1 (mul_le_mul_of_nonneg_right hv (mul_nonneg (pow_pos hR _).le (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price
end
