module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Record
import Mathlib.Tactic.Ring

/-! Read the compensated shell on a clear sphere. Pairing with the affine column and subtracting the disconnected word commute because both use the same inverse at the same inner time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Tuning Hulled)
open Network.Flow.Joint.Change (solution)
open Network.Flow.Joint.Density (solution_rates unknown_form)
open scoped Classical Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {F : Frame κ}
    {o : F.Tables} {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V) {α u : Wide} {τ : ℝ}
variable {δ ε ρ : ℝ}
open Real (exp)

open Meet Selection.Path Selection.Path.Series Move
open Meet.Resolvent (Sequence)
open Network.Flow.Joint.Density (bridgeMatrix)
open PowerSeries (coeff)
open WordJet (Direction)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}

open PowerSeries (C)

theorem rearrange (f : Fin F.ends.count → Direction) (G : Matrix κ κ Direction)
    (u : Direction) (i : ι) :
    (∑ b, u * f b * tensor s C G b i) =
      ∑ c, C (s.spread (c,i)) * (u * ∑ a, (∑ b, C (F.ends.right a b) * f b) * G a c) := by
  simp only [tensor,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
theorem pair (o : F.Tables) (α : Wide) (p : Hulled) (hp : Flow.Room.Terminal F F.bound p)
    (Y : Flow.Family → Direction) (a : ℤ) (m : ℕ) (i : ι) (b : Fin F.ends.count) :
    C ((1/2:ℝ)^m * (F.placed 1).level α (Flow.Room.tag p)) *
      (∑ d, term o α C Y b d (a,m,p,i)) =
    C (F.ratio.val^(3*(m+1))) *
      (Y (Flow.join p.1 (F.limb b (Flow.Room.tag p,m))) -
        Y p.1 * Y (F.limb b (Flow.Room.tag p,m))) := by
  let M := (F.placed 1).level α (Flow.Room.tag p)
  have hm : 0 < M := Flow.Weight.level_pos _ _ _
  have he : ((1/2:ℝ)^m * M) * (F.swell m * M⁻¹) = F.ratio.val^(3*(m+1)) := by
    rw [mul_mul_mul_comm,mul_inv_cancel₀ hm.ne',mul_one,Frame.swell,
      ← mul_assoc,← mul_pow,div_mul_cancel₀ _ two_ne_zero,one_pow,one_mul]
  have hC : C ((1/2:ℝ)^m * M) * (C (F.swell m) * C (M⁻¹)) = C (F.ratio.val^(3*(m+1))) := by
    rw [← map_mul,← map_mul,he]
  rw [Fintype.sum_bool,term_eq,term_eq]
  simp only [place,raw_paid F o p hp,sign,ite_true,Bool.false_eq_true,ite_false,map_neg]
  let w := F.limb b (Flow.Room.tag p,m)
  change C ((1/2:ℝ)^m * M) *
      (C (F.swell m) * C (M⁻¹) * Y (Flow.join p.1 w) +
       -C (F.swell m) * C (M⁻¹) * (Y p.1 * Y w)) = _
  rw [← hC]
  unfold w
  ring

theorem contraction (α : Wide) (p : Hulled) (hp : Flow.Room.Terminal F F.bound p)
    (Y : Flow.Family → Direction) (G : Matrix κ κ Direction) (a : ℤ) (m : ℕ) (i : ι) :
    C ((1/2:ℝ)^m * (F.placed 1).level α (Flow.Room.tag p)) *
      assembled s α C Y G (a,m,p,i) = value s Y G p m i := by
  let f := fun b => Y (Flow.join p.1 (F.limb b (Flow.Room.tag p,m))) -
    Y p.1 * Y (F.limb b (Flow.Room.tag p,m))
  refine Eq.trans ?_ (rearrange s f G (C (F.ratio.val^(3*(m+1)))) i)
  change C ((1/2:ℝ)^m * (F.placed 1).level α (Flow.Room.tag p)) *
    (∑ b : Fin F.ends.count × Bool, term o α C Y b.1 b.2 (a,m,p,i) * tensor s C G b.1 i) = _
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  erw [← Finset.sum_mul,← mul_assoc,pair o α p hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
