module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix a common threshold for all constants independent of the comparison radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Trial

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Variation (Power)
open Source.Expansion (counter magnetic)
open Equator.Quiet.Profile.Insertion (dyadicCost dyadicCost_ge)
open Filter

variable {ν : Construction.Mesh.Grid.Law}


structure Budget (Y : Shell ν B G) (C H R : ℝ) : Prop where
  base : 2000 ≤ R
  gap : Y.μ⁻¹ ≤ R
  constant : C ≤ R
  separate : Y.D ≤ R
  counter : counter Y.T G.cost 0 ≤ R
  bulk : Y.P.A * (64^4*G.cost) ≤ R
  magnetic : 2*B*Source.Expansion.magnetic Y.P ≤ R
  central : 2*|Equator.Quiet.Profile.Insertion.Short.scalar Y.P Y.T G.cost + Equator.Quiet.Profile.Insertion.Short.fee Y.P Y.T G.cost Y.K H Y.σ| ≤ R
  point : |B * Y.P.magnetic| ≤ R
  opening : B * (Y.P.opening + Y.P.crossing) ≤ R
  fee : Source.Expansion.change Y.P Y.T G.cost Y.K H Y.σ ≤ R

theorem available (Y : Shell ν B G) (C H : ℝ) :
    ∀ᶠ R : ℝ in atTop, Budget Y C H R := by
  filter_upwards [eventually_ge_atTop 2000,eventually_ge_atTop Y.μ⁻¹,
    eventually_ge_atTop C,eventually_ge_atTop Y.D,eventually_ge_atTop (counter Y.T G.cost 0),
    eventually_ge_atTop (Y.P.A * (64^4*G.cost)),eventually_ge_atTop (2*B*Source.Expansion.magnetic Y.P),
    eventually_ge_atTop (2*|Equator.Quiet.Profile.Insertion.Short.scalar Y.P Y.T G.cost + Equator.Quiet.Profile.Insertion.Short.fee Y.P Y.T G.cost Y.K H Y.σ|),
    eventually_ge_atTop |B * Y.P.magnetic|,eventually_ge_atTop (B * (Y.P.opening + Y.P.crossing)),
    eventually_ge_atTop (Source.Expansion.change Y.P Y.T G.cost Y.K H Y.σ)] with R a b c d e f g h i j k
  exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩

namespace Budget

variable {Y : Shell ν B G} (h : Budget Y C H R) (hC : 1 ≤ C)
include h hC

theorem counting :
    Power R 14 (Source.Expansion.counter Y.T G.cost (C*R^12)) := by
  have hr := h.base
  have hc := zero_lt_one.trans_le hC
  have hp : 0 ≤ R := by linarith only [hr]
  have ha := Power.base hr (Source.Expansion.counter_nonneg ..) h.counter
  have hb := (Power.base hr hc.le h.constant).mul ((Power.base hr hp le_rfl).pow 12)
  have hd := ha.add hb
  rw [show Source.Expansion.counter Y.T G.cost 0 + C*R^12 =
      Source.Expansion.counter Y.T G.cost (C*R^12) by
    unfold Source.Expansion.counter
    rw [abs_zero,add_zero,abs_of_nonneg (by positivity : 0 ≤ C*R^12)]] at hd
  exact hd

end Budget
end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
