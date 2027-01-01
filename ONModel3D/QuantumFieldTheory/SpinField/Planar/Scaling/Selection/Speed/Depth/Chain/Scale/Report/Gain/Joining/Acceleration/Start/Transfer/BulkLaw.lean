module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Channel

/-! The local action respects price changes at each inserted position, before any averaging. Taylor extraction preserves this identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Bulk

open Network.Volume (Space)
open Local (tone cap site region)
open Start.Contact (Setup)

variable {b : ℝ} {y : Space}

variable {B : Kernel} {a₀ : Wide} {E : Set (Flow.Family × Space)}

structure Law (F : Frame κ) (T : Tuning κ) (u r b : ℝ) (a₀ : Wide) (B : Kernel) : Prop where
  normal : Normal B
  agree : ∀ {w : Flow.Family} {X : Finset Site} {y : Space},
    Carrier F u r X w → (w,y) ∈ domain F T →
    ∀ {a a' : Wide}, a₀.val ≤ a.val → a₀.val ≤ a'.val →
      ∀ f g : Table.Map Flow.Family,
      (∀ v, Carrier F u r (insert (site r y) X) v →
        Slot.price F a.val v * f v = Slot.price F a'.val v * g v) →
      carry F false (point F T b a w y) * B f (point F T b a w y) =
        carry F false (point F T b a' w y) * B g (point F T b a' w y)

theorem law (h : Ample F T K) (hs : Setup F T u) (hb : Size F u r b)
    (hc : 1 ≤ c) (a₀ : Wide) (z : Table.Map Flow.Family)
    (d : Vector F) (A : Dual F) (L : Table.Map ℕ) :
    Law F T u r b a₀ (action F T K a₀ hc z d A L) :=
  ⟨action_normal F T K a₀ hc z d A L,fun {_ _ _} hw hy {_ _} ha ha' f g he =>
    action_natural hs hc (site_input h hs hb hw hy) ha ha' z d A L f g he⟩

theorem Law.vanish (h : Law F T u r b a₀ B) (hw : Carrier F u r X w)
    (hy : (w,y) ∈ domain F T) (ha : a₀.val ≤ a.val) (f : Table.Map Flow.Family)
    (hf : ∀ v, Carrier F u r (insert (site r y) X) v → f v = 0) :
    B f (point F T b a w y) = 0 := by
  have ht := h.agree hw hy ha ha f 0 (fun v hv => by rw [hf v hv]; rfl)
  rw [map_zero] at ht
  exact mul_left_cancel₀ (carry_pos ..).ne' ht

open scoped NNReal

abbrev Expansion (B : ℝ → Kernel) (K : ℝ) (s : ℝ≥0) (t : ℝ) :=
  Series (fun _ _ => True) B K s t

theorem law_coeff {B : ℝ → Kernel} {s : ℝ≥0} {t : ℝ}
    (e : Expansion B K s t) (hs : 0 < s) (h : ∀ x, Law F T u r b a₀ (B x)) (n : ℕ) :
    Law F T u r b a₀ (e.z n) := by
  refine ⟨e.normal n,?_⟩
  intro w X y hw hy a a' ha ha' f g he
  exact e.match_value hs _ _ _ _ _ _ (fun x => (h x).agree hw hy ha ha' f g he) n

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
