module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fixed normalized frame supplies the near exchange and all the
elementary lattice bounds. The two large gates may then shrink together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}


def threshold {Y : Design ν G} (X : Choice Y m p C) : ℝ :=
  max 40 (max X.N (Y.Y.P.n:ℝ))

structure Visit (F : Frame) {T : Design F.ν G} {m : ℕ} {p C : ℝ} (X : Choice T m p C)
    (w : Window) (M a q₀ l : ℝ) : Prop where
  packet : Packet F T.Y w M a q₀ p C l
  deep : threshold X ≤ M
  tiny : w.u ≤ T.e

namespace Visit
variable (h : Visit F X w M a q₀ l)
include h

theorem trim (hℓ : 1 ≤ ℓ) (hl : ℓ ≤ w.L) :
    Visit F X (shrink w ℓ) M a q₀ l :=
  ⟨h.packet.shrink hℓ hl,h.deep,h.tiny⟩

theorem large : 40 ≤ M := (le_max_left ..).trans h.deep

theorem late : X.N ≤ M := ((le_max_left ..).trans (le_max_right ..)).trans h.deep

theorem slow : q₀ ≤ 1/8 :=
  h.packet.small.2.trans (X.p_range.2.trans (T.small.2.trans (by norm_num)))

theorem basic : Ready F T.Y.P T.K := by
  have hn : (T.Y.P.n:ℝ) ≤ M := ((le_max_right ..).trans (le_max_right ..)).trans h.deep
  have hu := add_one_le_exp F.t
  have hl := h.packet.range
  have hp := (exp_pos _).trans_le hl
  have hs := h.packet.common.choose_spec.1.ready.small
  have ht := h.packet.time
  exact ready F T.Y.P T.large T.bound
    (h.packet.smooth.symm ▸ pow_pos hp 2)
    (by rw [h.packet.smooth]; nlinarith only [hs,hp])
    (by linarith only [h.large,ht,hu]) (by linarith only [hn,ht,hu])

theorem allowance (hr : X.Z ≤ R) :
    Allowance F T.Y w a M p C T.K X.D X.E₀ R T.α T.n :=
  ⟨T.optic,h.basic,X.resources R hr,X.near.trans hr,T.order,T.pos,
    X.exchange F rfl w M a q₀ l h.packet
      (by linarith only [h.packet.inner,h.tiny,T.small.2])⟩

theorem smooth (hB : 1 ≤ B) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hg : Test B x g) (J : Site → ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (observe F w q g J i) :=
  regular T.optic.free h.basic.2.2.1 (frame_bound h.packet)
    (zero_lt_one.trans_le h.packet.test) hB hq hg J i

end Visit
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
