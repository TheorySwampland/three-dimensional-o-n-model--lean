module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Step

/-! At each active slot the other factors and all previously retained level sets are measurable on its exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open SiteData (shadow)
open Meet.Marker (word Second)
open scoped Classical

variable {μ : FieldLaw 2} {X Y Z W : Field 2 → ℝ}
    {x y : Point 2} {r R D C δ : ℝ}

open Network.Diagram (radius_triangle radius_distance_comm)

variable {t : ℝ} {j n : ℕ}
open Recovery.Letter
open SiteData (motif motif_measurable motif_le local_motif shadow_le Budget)
variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {b : ℝ}
open Meet.Marker (portions weight moment Iteration mix)
variable {I : Type} [Fintype I] {p : I → Spot} {S : Finset I} {m : I → ℕ} {i : I}

def values (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ t : ℝ) (p : I → Spot) :=
  fun i => (p i).read μ V δ t

def events (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ t b : ℝ) (p : I → Spot) :=
  fun i j => flag b ((p i).read μ V δ t j)

def Apart (p : I → Spot) := ∀ i k, i ≠ k →
  (p i).R + (p k).R ≤ radius ((p i).y-(p k).y)

local notation "val₀" => values μ V δ t p
local notation "evt" => events μ V δ t b p

theorem capped_weight : Capped μ.toMeasure (Meet.Marker.weight evt val₀ S m) :=
  (Capped.product (S := univ) (fun i _ => Capped.product (S := range (m i)) (fun j _ =>
    ((p i).capped μ V δ t j).flagged b))).mul
      (Capped.product (S := S) (fun i _ => (p i).capped μ V δ t (m i))).square

theorem weight_nonneg : 0 ≤ᵐ[μ.toMeasure] Meet.Marker.weight evt val₀ S m :=
  .of_forall fun _ => mul_nonneg (prod_nonneg fun _ _ =>
    prod_nonneg fun _ _ => flag_nonneg ..) (sq_nonneg _)

theorem exterior (ht : 4 ≤ t) (hp : Apart p) (hi : i ∉ S) :
    Measurable[info ((p i).outside t (m i))] (Meet.Marker.weight evt val₀ S m) := by
  let Y := info ((p i).outside t (m i))
  have h₁ (k j) (h : k ≠ i ∨ j < m i) : Measurable[Y] (val₀ k j) := by
    refine ((p k).measured μ V δ t j).mono (info_mono ?_) le_rfl
    by_cases hki : k = i
    · subst k
      exact (p i).earlier ht (h.resolve_left (not_not.mpr rfl))
    exact Spot.separate ht (hp i k (Ne.symm hki)) _ _
  have h₂ (k j) (hj : j ∈ range (m k)) : Measurable[Y] (evt k j) := by
    apply flag_measurable
    apply h₁
    by_cases hki : k = i
    · subst k
      exact Or.inr (mem_range.mp hj)
    exact Or.inl hki
  let _ : MeasurableSpace (Field 2) := Y
  exact Measurable.mul
    (univ.measurable_fun_prod (f := fun k ω => ∏ j ∈ range (m k), evt k j ω) fun k _ =>
      (range (m k)).measurable_fun_prod (f := evt k) (h₂ k))
    ((S.measurable_fun_prod (f := fun k => val₀ k (m k)) fun k hk =>
      h₁ k (m k) (Or.inl (ne_of_mem_of_not_mem hk hi))).pow_const 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
