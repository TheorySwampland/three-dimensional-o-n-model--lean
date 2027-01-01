module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Stage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Apply the full-window estimate to mixed physical parameters. -/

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

namespace Stage
variable (h : Stage F X τ M B a q₀ H)
include h

theorem full (hD : 1 ≤ D) (hκ : 0 < η) (hp : 4*p ≤ η)
    (hd : Range B ρ L c x (τ.b_f*M/100))
    (hq : ContDiff ℝ ∞ (Function.uncurry q)) (hs : Shape B ρ L c (q r))
    (hj : Limits B (band τ M).L D q r m) (hg : Test B x g)
    (hJ : Suitable F B c J) (i : Fin 3) (hk : k+1 ≤ m)
    (v : Fin k → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |value F (band τ M) q g J i r v| ≤
      Balance.measure a B η (wideFee X D H) L (lengthPower T m) *
        exp (spatialPower T*Balance.profile ρ c x) := by
  have hb := hd.positive
  have hf := zero_lt_one.trans_le h.unit.packet.test
  have hu := h.unit.global_bound (q := units B q) (r := r) h.widths h.test hd.normalize (hs.normalize hd) hD
    (units_smooth hq B) (hj.normal hb (zero_le_one.trans hD) (Moment.shifted τ M B))
    h.scaled h.price (Unit.suitable hb c hJ) i (hg.normalize hb) hk v hv
  have he := unit_value hb T.optic.free h.unit.basic.2.2.1 (frame_bound h.unit.packet)
    (adjusted_window τ M hb) hf hq hg J i r v
  refine convert_wide X hD h.price hd hp hκ he hu ?_
  rcases le_total B 1 with h₁|h₁
  · rw [small_window τ M ⟨hb,h₁⟩]
    change |value F (band τ M) q g J i r v - value F (band τ M) q g J i r v| ≤ _
    rw [sub_self,abs_zero]
    have ht := shift_pos X hD h.price
    positivity
  have hm := h.move h₁
  have hz : ∀ z, |J z| ≤ 1 :=
    hJ.elim (fun hw => hw.bound) (fun hw z => (hw z).trans (min_le_left ..))
  exact h.original.offset hm h.threshold rfl rfl rfl le_rfl (hm.allowed hd)
    (Parameter.original hs hd h₁ _) (fun _ hy => hm.full hd hs hy) h.drift h.price hD hq hj hz i hg hk v hv

end Stage
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
