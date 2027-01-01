module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Range

/-! Absolute integrability on the whole exterior survives deleting
each older mark, because the insertion always misses its sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Network.Flow.Joint.Density (pointSet indexed tipAt)
open Flow.Room (slot_eq)
open Filter MeasureTheory
open Flow.Mark (Leg)
open scoped Classical
variable {ι : Type}

open Chain (chamber up down clamp field excludes field_open)
open Module

variable {J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (D₁ : Matrix κ κ J) (hf : Fit F) (he : F.ends = b.ends)
    {V : Family → J} (hz : b.Printed L D F V)
    (hp : Slot.Placement F (1/3)) (K : Point 2 → Space J →ₗ[J] J)

local notation "I₁" => field b L D D₁ K F
local notation "P" => Fin F.ends.count × Fin F.ends.count

include hf he hz hp in
theorem marked_integrable (hw : Enclosure F w q)
    (base : ∀ v, Enclosure F v q → Plain v →
      ∀ μ : Dual ℝ J, IntegrableOn (fun y => μ (I₁ v y)) (tail F N q)) :
    ∀ μ : Dual ℝ J, IntegrableOn (fun y => μ (I₁ w y)) (tail F N q) := by
  refine chamber hf hp (fun v => ∀ μ : Dual ℝ J,
    IntegrableOn (fun y => μ (I₁ v y)) (tail F N q)) base ?_ hw
  intro v i z hv hc hd hu μ
  let a (p : P) := clamp F (Book.entry D) p * V (down F v z p.1)
  let f (p : P) (y : Point 2) := μ (a p * I₁ (up F v z p.2) y)
  have hi (p : P) (_ : p ∈ univ) : IntegrableOn (f p) (tail F N q) :=
    hu p.2 (μ.comp (LinearMap.mulLeft ℝ (a p)))
  have hs : IntegrableOn (fun y => ∑ p, f p y) (tail F N q) := integrable_finsetSum _ hi
  refine ((hd μ).sub hs).congr_fun ?_ (measurable_tail F N q)
  intro y hy
  rw [covered F N q v,Set.mem_iUnion] at hy
  obtain ⟨j,hj⟩ := hy
  simp only [Pi.sub_apply]
  rw [field_open b L D y D₁ hf hc he hz hv.proper hp K,
    excludes (N := N) (m := j) hc hv hj]
  simp only [Bool.false_eq_true,ite_false,map_sub,map_sum,f,a,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
