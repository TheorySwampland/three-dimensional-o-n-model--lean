module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Static

/-! All seam transitions depend on the physical observation on the old support only. This property is linear and survives every Taylor coefficient. -/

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

open Transfer (Normal)

structure Law (F : Frame κ) (u r : ℝ) (a₀ : Wide) (D : Operator) : Prop where
  normal : Normal D
  agree : ∀ {w : Flow.Family} {X : Finset Site} {m : ℕ}, Carrier F u r X w → IsMark w m →
    ∀ {a b : Wide}, a₀.val ≤ a.val → a₀.val ≤ b.val →
      ∀ f g : Table.Map Flow.Family,
      (∀ v, Carrier F u r X v → Slot.price F a.val v * f v = Slot.price F b.val v * g v) →
      Slot.price F a.val w * D f (a,m,w) = Slot.price F b.val w * D g (b,m,w)

namespace Law

variable {D E : Operator} (h : Law F u r a₀ D)

theorem add (h : Law F u r a₀ D) (h' : Law F u r a₀ E) : Law F u r a₀ (D+E) := by
  refine ⟨h.normal.add h'.normal,?_⟩
  intro w X m hw hm a b ha hb f g he
  change _ * (D f _ + E f _) = _ * (D g _ + E g _)
  rw [mul_add,mul_add,h.agree hw hm ha hb f g he,h'.agree hw hm ha hb f g he]

theorem smul (h : Law F u r a₀ D) (k : ℝ) : Law F u r a₀ (k • D) := by
  refine ⟨Transfer.smul_normal h.normal,?_⟩
  intro w X m hw hm a b ha hb f g he
  change _ * (k * D f _) = _ * (k * D g _)
  rw [mul_left_comm,mul_left_comm (Slot.price F b.val _),h.agree hw hm ha hb f g he]

theorem sum {ι : Type} (S : Finset ι) {D : ι → Operator}
    (h : ∀ i ∈ S, Law F u r a₀ (D i)) : Law F u r a₀ (∑ i ∈ S, D i) := by
  refine ⟨Transfer.Normal.sum S fun i hi => (h i hi).normal,?_⟩
  intro w X m hw hm a b ha hb f g he
  change _ * Table.eval (a,m,w) ((∑ i ∈ S, D i) f) =
    _ * Table.eval (b,m,w) ((∑ i ∈ S, D i) g)
  simp only [_root_.sum_apply,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).agree hw hm ha hb f g he

theorem vanish (h : Law F u r a₀ D) (hw : Carrier F u r X w) (hm : IsMark w m)
    (ha : a₀.val ≤ a.val) (f : Table.Map Flow.Family)
    (hf : ∀ v, Carrier F u r X v → f v = 0) : D f (a,m,w) = 0 := by
  have ht := h.agree hw hm ha ha f 0 (fun v hv => by rw [hf v hv]; rfl)
  rw [map_zero] at ht
  exact mul_left_cancel₀ (Slot.price_pos ..).ne' ht

end Law

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
