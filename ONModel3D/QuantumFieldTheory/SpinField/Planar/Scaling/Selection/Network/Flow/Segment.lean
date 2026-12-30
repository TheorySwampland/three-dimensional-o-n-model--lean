module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Scene

/-! Read a single chain in any of the orders that place the two families
of legs on opposite sides of its marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound run)

variable {n : ℕ} {q : Sphere} {v w : Family} {A B Δ : ℝ}
    {κ : Type} [Fintype κ] {K : Kernel 2} {k : Kit κ}

theorem allLegs_inner (Δ : ℝ) (h : ∀ i, Enclosed q (w.2 i).pin) :
    allLegs (innerLeg Δ q) w = allLegs (fieldAt Δ) w ∧ allLegs (outerLeg Δ q) w = 1 := by
  constructor
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [innerLeg,ite_eq_left (h i)]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [outerLeg,ite_eq_left (h i),ite_self]

theorem allLegs_outer (Δ : ℝ) (h : ∀ i, ¬ Enclosed q (v.2 i).pin) :
    allLegs (outerLeg Δ q) v = allLegs (fieldAt Δ) v ∧ allLegs (innerLeg Δ q) v = 1 := by
  constructor
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [outerLeg,ite_eq_right (h i)]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [innerLeg,ite_eq_right (h i),ite_self]

/-- One chain, acting on the lower family, read by the upper one. -/
def segment (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (B : ℝ) (q : Sphere) (n : ℕ) (v w : Family) : ℝ :=
  Mobius.Table.value K (allLegs (fieldAt Δ) v * run K Δ k B q.1 q.2.val n (allLegs (fieldAt Δ) w))

namespace Scene

variable (h : Scene A B q n v w) (hs : Sound K Δ k A B)
include h hs

theorem read {x : Family} (hx : Legal A B x.2) (h₀ : n = 0 → Plain x)
    (h₁ : ∀ j, n = j + 1 → OneChain x q j)
    (h₂ : ∀ f, allLegs f x = allLegs f v * allLegs f w) :
    reference K Δ k A B x = segment K Δ k B q n v w := by
  rw [reference_eq hx,segment]
  cases n with
  | zero => rw [(h₀ rfl).plot hs hx,h₂,run]
  | succ n =>
    obtain ⟨ho,ho'⟩ := allLegs_outer Δ (h.outer hs.one_lt.le hs.large (Nat.succ_ne_zero n))
    obtain ⟨hi,hi'⟩ := allLegs_inner Δ (h.inner hs.one_lt.le hs.large (Nat.succ_ne_zero n))
    rw [(h₁ n rfl).plot hs hx,h₂,h₂,ho,ho',hi,hi',mul_one,one_mul]

theorem read_front :
    reference K Δ k A B (join (join (ring q n) v) w) = segment K Δ k B q n v w := by
  refine h.read hs h.front ?_ ?_ ?_
  · rintro rfl
    exact ((Plain.ring q).join h.outside).join h.inside
  · rintro j rfl
    exact ((OneChain.ring q j).join_right h.outside).join_right h.inside
  · intro f
    rw [allLegs_join,allLegs_join,allLegs_ring,one_mul]

theorem read_middle :
    reference K Δ k A B (join v (join (ring q n) w)) = segment K Δ k B q n v w := by
  refine h.read hs h.middle ?_ ?_ ?_
  · rintro rfl
    exact h.outside.join ((Plain.ring q).join h.inside)
  · rintro j rfl
    exact OneChain.join_left h.outside ((OneChain.ring q j).join_right h.inside)
  · intro f
    rw [allLegs_join,allLegs_join,allLegs_ring,one_mul]

end Scene

/-- A family without legs or marked spheres. -/
def vacant : Family := ⟨0,Fin.elim0⟩

theorem allLegs_vacant (f : QFTInfra.Foundation.Point 2 × Critical.Spacing × Fin 2 → Mobius.Table) :
    allLegs f vacant = 1 := Finset.prod_of_isEmpty (ι := Fin 0) _

theorem Scene.read_vacant (h : Scene A B q n v vacant) (hs : Sound K Δ k A B) :
    reference K Δ k A B (join (ring q n) v) = segment K Δ k B q n v vacant := by
  refine h.read hs (Legal.join (legal_ring _ _ _ _) h.left h.from_ring) ?_ ?_ ?_
  · rintro rfl
    exact (Plain.ring q).join h.outside
  · rintro j rfl
    exact (OneChain.ring q j).join_right h.outside
  · intro f
    rw [allLegs_join,allLegs_ring,allLegs_vacant,one_mul,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
