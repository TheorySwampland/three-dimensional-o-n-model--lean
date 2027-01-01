module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Law

/-! Incoming scalar and exterior kernel use different prices. Equality of physical values is sufficient for the product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Start.Contact (Setup)

def Invariant (z : Table.Map Root) :=
  ∀ (a b : Wide) (m : ℕ) (w : Flow.Family), z (a,m,w) = z (b,m,w)

def Exterior (F : Frame κ) (u r : ℝ) (a₀ : Wide) (b : Pair F) (D : Operator) :=
  ∀ {w : Flow.Family} {X : Finset Site} {m : ℕ}, Carrier F u r X w → IsMark w m →
    ∀ {a a' : Wide}, a₀.val ≤ a.val → a₀.val ≤ a'.val →
      ∀ f g : Table.Map Flow.Family,
      (∀ v, Carrier F u r X v → Slot.price F a.val v * f v = Slot.price F a'.val v * g v) →
      Slot.price F a.val (outer F b (a,m,w)) * D f (a,m,w) =
        Slot.price F a'.val (outer F b (a',m,w)) * D g (a',m,w)

variable {D : Operator} {j : Bool} {z : Table.Map Root}

theorem product_value (hf : Fit F) (hw : Carrier F u r X p.2.2) (hm : IsMark p.2.2 p.2.1)
    (hu : u ≤ 1) (ha : a₀.val ≤ p.1.val) (f : Table.Map Flow.Family) :
    Slot.price F p.1.val p.2.2 * combine F b j a₀ c z D f p =
      c * (Transfer.price F true a₀ (word F b j p) * z p) *
        (Slot.price F p.1.val (outer F b p) * D f p) := by
  change _ * (c * (z p * retain F b j a₀ (D f) p)) = _
  rw [retain_exact hf hw hm hu ha,ratio]
  simp only [Transfer.price]
  have h := Slot.price_pos F p.1.val p.2.2
  field_simp

theorem product_law (hs : Setup F T u) (hc : Invariant z)
    (hn : Transfer.Normal D) (hd : Exterior F u r a₀ b D) (j : Bool) (c : ℝ) :
    Law F u r a₀ (combine F b j a₀ c z D) := by
  refine ⟨combine_normal F b j a₀ c z hn,?_⟩
  intro w X m hw hm a a' ha ha' f g he
  rw [product_value (p := (a,m,w)) hs.fit hw hm hs.small ha,
    product_value (p := (a',m,w)) hs.fit hw hm hs.small ha',
    hc a a' m w,hd hw hm ha ha' f g he]
  cases j <;> rfl

theorem observe_law (hs : Setup F T u) (b : Pair F) : Exterior F u r a₀ b (observe F b) := by
  intro w X m hw hm a a' ha ha' f g he
  rw [observe,N.pre_apply,N.pre_apply]
  exact he _ (support (p := (a,m,w)) hs.fit hw hm hs.templates b).2

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
