module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Bound
import Mathlib.Tactic.Linarith

/-! A single distance-band approximation with a common exponent for
the two endpoints and the ordinary scalar pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Source.Expansion (Family affine Series Line Schedule)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient)

namespace Endpoint

open Source.Tail (Patch)
open Moment.Trial (Run Budget schedule)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Variation (Power)

variable {F : Frame} {a B C H K l r d q x b u v p M t R : ℝ} {z : Site}
    {S : Schedule F.ν B} {f g ω : Point 2 → ℝ} {n : ℕ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {w : Window}
    {J : Site → ℝ} {i : Fin 3} {e : Mode}


theorem site (h : Packet F Y w M a q p C l) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hf : Trial.SourceData f g B H) (hs : Trial.Length F w ω M p R)
    (hz : Trim.useAt F w i R⁻¹ R z)
    (hw : Patch F Y.P f g (F.mass f)) (hK : Y.P.C^2 ≤ R)
    (hr : Budget Y C H R) (hσ : 80 ≤ (n:ℝ)*(Y.σ/2)) (hq : q ≤ 1/8)
    (hj : Bound F e J) :
    Trim.Approx (R^((53+14*n:ℕ):ℝ)) (R^(-(8:ℝ)))
      (fun t => J z * curve F w a f ω g e z t) := by
  let T := schedule Y hB hH (C*R^12) (F.mass f)
  have he := Trial.envelope (S := T) hw rfl
  have hd := Trial.run h hB hH hf hs hz he
  have hn : Power R 1 T.N := Power.base hr.base Y.separate.pos.le hr.separate
  have hu : Power R 1 (T.P.C^2) := Power.base hr.base (sq_nonneg _) hK
  have hb : 0 < Trial.hole F Y z := hd.line.ready.positive.trans_le
    (hd.line.left.1.trans hd.line.left.2)
  have hi : Power R 2 (Trial.hole F Y z)⁻¹ := hr.inverse rfl hz.2.1.le
  have hh : Power R 16 (cost T) := cost_power hr h.budget hB hH _
  have hc : Power R 18 (cash T) := power hr h.budget hB hH _
  have hj' := factor_power hj hr.base hz.2.2
  have ht := Trial.small (Y := Y) (n := n) (by linarith only [hσ]) hi hb
  exact ((approx hd hw rfl hq ht e).scale (J z)).mono (amount_bound hu hh hj')
    (loss_bound hu hn hc hj' hb hi hσ)

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
