module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Run
import Mathlib.Tactic.Positivity

/-! Select the exact numerator series or a reset approximation according to the primitive scale. -/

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

variable (h : Run F S a l q X b w.u w.v z f g ω K)
include h

def amount {ν : Construction.Mesh.Grid.Law} {B : ℝ} (S : Schedule ν B)
    (K b r : ℝ) :=
  (8*S.high^2*r^(-(14:ℝ))+4*(S.N*(S.full*b^(-(4:ℝ)))*(S.full*b^(-(4:ℝ)))))*K

def loss {ν : Construction.Mesh.Grid.Law} {B : ℝ} (S : Schedule ν B)
    (K b r : ℝ) :=
  ((S.N*S.fee*S.full + S.N*(S.fee+S.full)*S.fee)*(8*K)) *
    b^(-(10:ℝ))*r^(S.σ/2)

theorem Run.amount_le (hr : 0 < r) (ht : r ≤ t) :
    price S K t (F.pair w.u w.v z f ω/a^2) ≤ amount S K b r := by
  have hm := rpow_le_rpow_of_nonpos hr ht (by norm_num : -(14:ℝ) ≤ 0)
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_left h.centered (by norm_num))) h.envelope.nonneg

theorem Run.approx (hr : r ∈ Ioc (0:ℝ) b) :
    Trim.Approx (amount S K b r) (loss S K b r) (Trim.curve F w a f ω g z) := by
  let V := F.pair w.u w.v z f ω / a^2
  rcases le_total l r with hl|hl
  · have hh := h.envelope.adjusted h.line ⟨hl,hr.2⟩ V
    exact ⟨_,hh.mono (h.amount_le hr.1 le_rfl),fun t ht => h.comparison ⟨hl,hr.2⟩ ht V⟩

  have hh := h.envelope.true_series h.line V
  refine (Trim.Approx.exact_series hh).mono (h.amount_le hr.1 hl) ?_
  have hb := hr.1.trans_le hr.2
  have hp := hr.1
  have hK := h.envelope.nonneg
  have hN := S.separate
  have hf := S.fee_nonneg
  have hs := S.full_nonneg
  unfold loss
  positivity

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
