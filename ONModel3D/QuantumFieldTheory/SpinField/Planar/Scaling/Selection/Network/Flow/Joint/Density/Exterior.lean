module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Core

/-! Read the shell contributions of an exterior diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (E : F.Quantity o (Frame.Place r)) (he : E.weight = F.placed r)
    {N : Tuning κ} {H : Family → Sphere → J}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (h : ∀ {a : Family × Sphere}, Room.SoundAt F N F.bound a → atPlace u x D M π T E a = H a.1 a.2)
    (hz : ∀ {w : Family}, Room.Proper F w → w.1 = 0 →
      ∀ g : Sphere, (∃ l : ℤ, g.2.val = F.period^l) → H w g = 0)
    (ha : Room.Ample F N F.bound) (hf : Fit F) (hp : Slot.Placement F (1/3))

open Flow.Frame (wrap measurable_wrap shellsOnly measurable_shellsOnly)

include hx h₀ h hz in
theorem exterior {P : Type} [MeasurableSpace P] (σ : P × ℕ → Family)
    (hσ : Measurable σ) (q : P → Sphere) (hq : Measurable q) (a : ℕ) (c : Weight P) (p : P)
    (hc : ∀ n, let v := pad (σ (p,n)) (q p)
      |F.puff n| * F.diagram.amp v * Real.exp (max 0 (F.diagram.size v - c.size p)) ≤
        F.bound * c.amp p)
    (hr : ∀ n, Room.Region F N F.bound (σ (p,n)) (pad (σ (p,n)) (q p))
      {y | ((p,n),y) ∈ F.beyond N q a} 1) :
    Integrates F N σ (F.beyond N q a) p H (fun _ => 1)
      (result D M π T u x (F.exterior N E he (F.flat o) rfl σ hσ q hq a c) p) := by
  have hs := series D M π T E he σ hσ (F.beyond N q a) (F.measurableSet_beyond N hq a)
    (F.diagram.pull (fun t => pad (σ t) (q t.1))
      (measurable_pad.comp (hσ.prodMk (hq.comp measurable_fst))))
    (c.pull Prod.fst measurable_fst) (F.flat o) rfl hx h₀ p
    (v := fun n => pad (σ (p,n)) (q p)) (fun _ => rfl) (fun _ => rfl)
    (fun _ n => hc n) hr h hz
  simp only [factor_flat,map_one] at hs
  exact hs

variable {w : Family} {q : Sphere}
include hx h₀ h hz ha hf hp

theorem wrapped (hc : Room.Enclosure F w q) :
    Integrates F N wrap (F.beyond N Prod.snd 0) (w,q) H (fun _ => 1)
      (result D M π T u x (F.exterior N E he (F.flat o) rfl wrap measurable_wrap
        Prod.snd measurable_snd 0 F.hulled) (w,q)) :=
  exterior D M π T E he hx h₀ h hz wrap measurable_wrap Prod.snd measurable_snd 0 F.hulled (w,q)
    (ha.wrap_price hf w q) (ha.wrap_region hf hp hc)

theorem bare (hq : ∃ l : ℤ, q.2.val = F.period^l) (w : Family) :
    Integrates F N shellsOnly (F.beyond N Prod.snd 0) (w,q) H (fun _ => 1)
      (result D M π T u x (F.exterior N E he (F.flat o) rfl shellsOnly measurable_shellsOnly
        Prod.snd measurable_snd 0 Weight.one) (w,q)) :=
  exterior D M π T E he hx h₀ h hz shellsOnly measurable_shellsOnly Prod.snd measurable_snd
    0 Weight.one (w,q) (ha.shells_price hf q) (ha.shells_region hf hp hq w)

theorem core (hq : ∃ l : ℤ, q.2.val = F.period^l) (b : Fin F.ends.count) :
    Integrates F N (F.core' b) (F.beyond N id 1) q H (fun _ => 1)
      (result D M π T u x (F.exterior N E he (F.flat o) rfl (F.core' b) (F.measurable_core' b)
        id measurable_id 1 Weight.one) q) :=
  exterior D M π T E he hx h₀ h hz (F.core' b) (F.measurable_core' b) id measurable_id
    1 Weight.one q (ha.core_price hf b q) (ha.core_region hf hp hq b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
