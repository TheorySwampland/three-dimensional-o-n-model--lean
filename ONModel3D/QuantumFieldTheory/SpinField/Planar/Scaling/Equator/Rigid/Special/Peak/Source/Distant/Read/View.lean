module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Read.Setup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Specialize the physical data at an active site above the common
threshold. Derive each of the estimates used on the two regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

variable {R T N n P Z J E V : ℝ}

variable {C φ η : ℝ} {mode : Endpoint.Mode}
open Source.Distant (proximity)
open Scale (thin)

structure View (F : Frame) {A : ℝ} {G : Primitive.Control} (S : Shell F.ν A G)
    (w : Window) (M a q p D l b U δ K ρ L m : ℝ) (c x : Point 2)
    (ω g ω' : Point 2 → ℝ) (t φ N V T Z C : ℝ) (z : Site) (k P : ℝ) : Prop where
  data : Physical F S w M a q p D l b U δ K ρ L m c x ω g ω' t
  setup : Setup F.ν S b U K D δ φ N V T Z C
  later : N ≤ exp F.t
  room : Room G K D N T P k δ
  center : depth c ≤ P
  scale : L ≤ P
  distance : ‖F.position z‖ = k
  upper : k ≤ 4*w.L

namespace View

variable (v : View F S w M a q p D l b U δ K ρ L m c x ω g ω' t φ N V T Z C z k P)
include v

theorem mark : Mark F w z c k D K L δ :=
  v.room.mark v.center v.data.range.size v.scale v.data.supply.price.1 v.distance v.upper

theorem zone : Fee.Zone F S w M a q p D l b U δ (total F w ω g t) ω'
    z k (price K+1) (signal δ (weak δ ρ) k) := v.data.zone v.mark

theorem range : Scale.Range δ k := ⟨v.setup.small,v.room.magnitude⟩

theorem unit : 1 ≤ weak δ ρ := weak_one v.data.range.unit v.setup.small.1

theorem dose (hr : 1 ≤ r) (hu : r ≤ k)
    (hg : ∀ y, dist y (F.position z) ≤ r/10^5 → light g y) :
    Fee.Dose F (total F w ω g t) z r (thin δ k) S.σ :=
  Moment.Field.dose v.data.supply v.data.shape v.data.range v.data.frame.test
    v.data.nonneg v.data.unit (v.mark.shift.trans v.room.small_le) v.mark.field
    v.range hr hu v.distance hg (by linarith only [S.reserve,S.small.2])

theorem sparse (hb : k^δ ≤ B) (hg : ∀ y, B ≤ ‖y‖ → light g y) :
    Unit.Sparse B (total F w ω g t) :=
  Moment.Field.sparse v.data.supply v.data.shape v.data.range v.data.frame.test
    v.data.nonneg v.data.unit ((one_le_rpow v.room.magnitude v.setup.small.1.le).trans hb)
    (v.mark.shift.trans hb) (v.mark.field.trans hb) hg

theorem separation : N*k^δ ≤ k := by
  have he := v.room.threshold_le _ (fun _ h => h.grid)
  have hk := v.room.positive
  refine (mul_le_mul_of_nonneg_right he (rpow_nonneg hk.le _)).trans ?_
  rw [← rpow_add hk]
  exact (rpow_le_rpow_of_exponent_le v.room.magnitude
    (by linarith only [v.setup.small.2] : δ+δ ≤ 1)).trans_eq (rpow_one _)

end View

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
