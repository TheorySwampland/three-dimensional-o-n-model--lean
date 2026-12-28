module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Complete

/-! A read prefix leaves all positions and stopping indices outside
that prefix untouched. The prediction price is chosen on the prefix
before any of those new coordinates are drawn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset Scale NonGaussian
open Trial.Magnetic (Tag)
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)

def Inside (V : Finset Site) (L : Finset Tag) : Prop := ∀ q ∈ L, q.2.1 ⊆ V

structure MagneticPrice (U V : Finset Site) (F : Finset Tag → ℝ) (E A : ℝ) where
  H : Finset Tag → Site → ℝ
  error : 0 ≤ E
  constant : 0 ≤ A
  cover : ∀ ω : t.Ω U, ∀ b : ↥(t.B U), ∀ i : ℕ, i < t.f → (t.tag U ω b i).2.1 ⊆ V
  nonneg : ∀ L, Inside V L → ∀ x ∈ V, 0 ≤ H L x
  budget : ∀ L, Inside V L → ∑ x ∈ V, H L x ≤ A * (boxSum ν R / precision t.α ν R t.r)
  single : ∀ L, Inside V L → ∀ ω : t.Ω U, ∀ b : ↥(t.B U), ∀ i : ℕ, i < t.f →
    t.tag U ω b i ∉ L → F (insert (t.tag U ω b i) L) ≤
      F L + E + (t.tag U ω b i).2.2^2 *
        ∑ x ∈ V, H L x * windowMass (location t.r ω b) (t.length i) x

variable {U V : Finset Site} {b : ↥(t.B U)} {S : Finset ↥(t.B U)}

theorem record_redraw (hb : b ∉ S) (ω : t.Ω U) (z : t.Stops U) (q : ↥(Geometry.choices t.k b)) :
    t.record U (redraw b ω q) z S = t.record U ω z S := by
  unfold record
  exact image_congr fun i hi => by
    have h : i ≠ b := ne_of_mem_of_not_mem (mem_filter.mp hi).1 hb
    rw [tag,location,redraw_other h]
    rfl

theorem record_update (hb : b ∉ S) (ω : t.Ω U) (z : t.Stops U) (j : t.StopIndex) :
    t.record U ω (Function.update z b j) S = t.record U ω z S := by
  ext q
  rw [mem_record,mem_record]
  exact exists_congr fun a => and_congr_right fun ha => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hb)]

theorem record_insert (hb : b ∉ S) (ω : t.Ω U) (z : t.Stops U) (j : t.StopIndex) :
    t.record U ω (Function.update z b j) (insert b S) =
      if j.val < t.f then insert (t.tag U ω b j.val) (t.record U ω z S) else t.record U ω z S := by
  rw [record,filter_insert]
  split
  · rename_i hi
    rw [Function.update_self] at hi
    rw [image_insert,Function.update_self,ite_eq_left hi]
    exact congrArg (insert (t.tag U ω b j.val)) (t.record_update hb ω z j)
  · rename_i hi
    rw [Function.update_self] at hi
    rw [ite_eq_right hi]
    exact t.record_update hb ω z j

variable {t} {F : Finset Tag → ℝ} {E A : ℝ}

theorem MagneticPrice.record_inside (p : t.MagneticPrice U V F E A)
    (ω : t.Ω U) (z : t.Stops U) (S : Finset ↥(t.B U)) : Inside V (t.record U ω z S) := by
  intro q hq
  obtain ⟨b,_,hi,rfl⟩ := t.mem_record.mp hq
  exact p.cover ω b _ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
