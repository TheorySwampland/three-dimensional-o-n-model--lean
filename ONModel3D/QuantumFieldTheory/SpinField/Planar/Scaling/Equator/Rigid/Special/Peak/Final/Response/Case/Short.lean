module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Stage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Return the short-gate estimate to the original unit. -/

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

variable {τ : Rates} {σ μ : ℝ}

open Moment.Offset (widen)

theorem Stage.short (h : Stage F X τ M B a q₀ H) (hD : 1 ≤ D)
    (hB : B ∈ Icc (1/2:ℝ) 10) (hd : Range B 1 L c x (τ.b_f*M/100))
    (hℓ : 10^4 ≤ ℓ) (ht : ℓ^2 ≤ L) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hs : ShortShape B ℓ (q r)) (hj : Limits B ℓ D q r m) (hg : Test B x g)
    (i : Fin 3) (hk : k+1 ≤ m) (v : Fin k → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ k (fun t => read F (shrink (band τ M) ℓ) (q t) g i) r v| ≤
      shortFee X D H*a^2*ℓ^nearPower T m := by
  have hb := hd.positive
  obtain ⟨h₁,h₂,h₃⟩ := h.taller hB hℓ ht hd
  have hu := h.unit.compact_bound (q := units B q) (r := r) h₁ h₂ (short_units hs hb) hD (units_smooth hq B)
    (hj.normal hb (zero_le_one.trans hD) (Moment.shifted τ M B))
    h.scaled h.price i (hg.normalize hb) hk v hv
  have hw : shrink (Moment.shifted τ M B) (ℓ/B) =
      Unit.window B (widen (shrink (band τ M) ℓ) (aperture τ M B)) := by
    rw [adjusted_window τ M hb]
    rfl
  have he := unit_value hb T.optic.free h.unit.basic.2.2.1 (frame_bound h.unit.packet)
    hw (zero_lt_one.trans_le h₁) hq hg (fun _ => 1) i r v
  rw [show (fun t => read F (shrink (band τ M) ℓ) (q t) g i) =
    observe F (shrink (band τ M) ℓ) q g (fun _ => 1) i from
      funext fun _ => (read_one ..).symm]
  refine convert_short X hD h.price hB (by linarith only [hℓ]) he hu ?_
  change |value F _ q g _ i r v - value F (shrink (band τ M) ℓ) q g _ i r v| ≤ _
  rcases le_total B 1 with h'|h'
  · rw [small_window τ M ⟨hb,h'⟩]
    change |value F (shrink (band τ M) ℓ) q g _ i r v -
      value F (shrink (band τ M) ℓ) q g _ i r v| ≤ _
    rw [sub_self,abs_zero]
    have ht := shift_pos X hD h.price
    positivity
  have hm := h.move h'
  have hl : 1 ≤ ℓ := by linarith only [hℓ]
  exact (h.original.trim hl h₃).offset hm h.threshold rfl rfl rfl h₃ (hm.shortened hl ht hd)
    (local_height hl hs h' _) (fun _ hy => hm.limited hB.2 hs hy)
    h.drift h.price hD hq hj (fun _ => abs_one.le) i hg hk v hv

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
