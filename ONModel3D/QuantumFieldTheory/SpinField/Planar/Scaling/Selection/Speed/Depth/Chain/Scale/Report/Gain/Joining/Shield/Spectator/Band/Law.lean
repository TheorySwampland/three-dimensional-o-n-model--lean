module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkLaw

/-! An activated letter is priced on the same finite width interval as its graph. At a fixed width we preserve the full spatial support identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region budget)
open Network.Volume (Space)
open scoped Classical Topology NNReal

variable {κ I Z : Type} {F : Frame κ} {T : Tuning κ} {u r K b t : ℝ}
    {X Y : Finset Site} {η θ a : Wide}
    {w : Flow.Family} {y : Space} {B : Kernel} {E : Set (Flow.Family × Space)}
    {x : ℝ → Kernel} {s : ℝ≥0}

structure Law (F : Frame κ) (T : Tuning κ) (u r b : ℝ) (a₀ θ : Wide) (B : Kernel) : Prop where
  normal : Normal B
  agree : ∀ {w : Flow.Family} {X : Finset Site} {y : Space},
    Carrier F u r X w → (w,y) ∈ Bulk.domain F T →
    ∀ {a a' : Wide}, a₀.val ≤ a.val → a₀.val ≤ a'.val →
      (a = a' ∨ (a.val ≤ θ.val ∧ a'.val ≤ θ.val)) →
      ∀ f g : Table.Map Flow.Family,
      (∀ v, Carrier F u r (insert (site r y) X) v →
        Slot.price F a.val v * f v = Slot.price F a'.val v * g v) →
      carry F false (Bulk.point F T b a w y) * B f (Bulk.point F T b a w y) =
        carry F false (Bulk.point F T b a' w y) * B g (Bulk.point F T b a' w y)

theorem Law.vanish (h : Law F T u r b η θ B) (hw : Carrier F u r X w)
    (hy : (w,y) ∈ Bulk.domain F T) (ha : η.val ≤ a.val) (f : Table.Map Flow.Family)
    (hf : ∀ v, Carrier F u r (insert (site r y) X) v → f v = 0) :
    B f (Bulk.point F T b a w y) = 0 := by
  have ht := h.agree hw hy ha ha (.inl rfl) f 0 (fun v hv => by rw [hf v hv]; rfl)
  rw [map_zero] at ht
  exact mul_left_cancel₀ (carry_pos ..).ne' ht

theorem law_coeff {B : ℝ → Kernel} {s : ℝ≥0} {t : ℝ}
    (e : Bulk.Expansion B K s t) (hs : 0 < s) (h : ∀ x, Law F T u r b η θ (B x)) (n : ℕ) :
    Law F T u r b η θ (e.z n) := by
  refine ⟨e.normal n,?_⟩
  intro w X y hw hy a a' ha ha' hd f g he
  exact e.match_value hs _ _ _ _ _ _ (fun x => (h x).agree hw hy ha ha' hd f g he) n


structure Input (F : Frame κ) (T : Tuning κ) (u r b : ℝ) (η θ : Wide)
    (K : ℝ) (s : ℝ≥0) (t : ℝ) where
  arc : ℝ → Kernel
  law : ∀ y, Law F T u r b η θ (arc y)
  expansion : Bulk.Expansion arc K s t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
