module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Leaf

/-! Read the shell contributions of a contact diagram. -/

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

include hx h₀ h hz ha hf hp in
theorem halo (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    {w : Family} {q : Sphere} (hc : Room.ClearAt F w q) (b : Fin 2) :
    Integrates F N (F.husk N) (F.shells N) (w,q,b) H (fun n => π (factor u x D M G n))
      (result D M π T u x (F.halo N E he G hG) (w,q,b)) := by
  exact series D M π T E he (F.husk N) (F.measurable_husk N) (F.shells N)
    (F.measurableSet_shells N) (F.diagram.pull (F.husk N) (F.measurable_husk N))
    (F.rest r) G hG hx h₀ (w,q,b) (v := fun n => F.husk N ((w,q,b),n))
    (fun _ => rfl) (fun _ => rfl) (fun _ n => ha.husk_price w q b n)
    (ha.halo hf hp hc b) h hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
