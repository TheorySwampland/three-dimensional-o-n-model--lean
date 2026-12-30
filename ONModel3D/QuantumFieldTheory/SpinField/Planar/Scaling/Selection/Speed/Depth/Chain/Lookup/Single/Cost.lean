module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Visit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Pass.Cost

/-! The full and masked signals differ by one bounded central mark.
A fixed stable terminal lookup therefore has vanishing erasure cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single

open Critical Filter MeasureTheory StatisticalMechanics
open Recovery.Letter Recovery.Letter.Restart Recovery.Layer.Match
open Recovery.Layer.Band.Tree (one)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {ν : State} {η Δ B : ℝ} {D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)}

def full (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z : ℝ)
    (D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)) :=
  Draw.step m (Tag.mark (A := A)) z (Stair.coefficient m (Tag.menu ψ f) g)
    (Stair.color J Prod.snd) D

theorem erase_distance (ψ : RealTest) (f : I → RealTest) (g : J → RealTest)
    (hD : Draw.Stable D B) (hΔ : Δ < 3) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
      ∀ {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L) (i : Site) (σ : Ω),
        ((one P m (Lookup.update ψ f g m z D)).output.distance
          (one P m (full ψ f g m z D)).output i σ) ≤ η := by
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) g
  have hc := (Mask.height_limit W hΔ).const_mul B
  rw [mul_zero] at hc
  filter_upwards [hc.eventually_le_const hη] with m hm
  intro z L P i σ
  refine Mask.bind_bound _ _ _ η fun a => ?_
  refine (hD.bound _ _).trans ((mul_le_mul_of_nonneg_left ?_ hD.nonneg).trans hm)
  have hz : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hw' := (abs_nonneg _).trans (hw m (.inl (none,0)) 0 (by simp [mem_box_norm]))
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hw' hz)).mpr fun d => by
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact Mask.reading_bound hz (hw m d) _ _

theorem extend_distance {L : ℕ} {X Y Z : Sensor A 0 L}
    (hd : ∀ i σ, X.distance Y i σ ≤ η/2) (ρ : State) (i : Site)
    (hc : (∫ σ, Y.distance Z i σ ∂ρ.toMeasure) ≤ η/2) :
    (∫ σ, X.distance Z i σ ∂ρ.toMeasure) ≤ η := by
  have hi := (Y.distance_test Z i).integrable ρ.toMeasure
  refine (integral_mono ((X.distance_test Z i).integrable ρ.toMeasure)
    ((integrable_const (η/2)).add hi) (fun σ => ?_)).trans ?_
  · exact (Draw.variation_triangle _ (Y.read σ i) _).trans
      (add_le_add (hd i σ) le_rfl)
  rw [integral_add' (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact (add_le_add le_rfl hc).trans_eq (add_halves _)

theorem extend_match {L : ℕ} {X Y Z : Sensor A 0 L}
    (hd : ∀ i σ, X.distance Y i σ ≤ η/2) (h : Tag.Match ν (η/2) Y Z) :
    Tag.Match ν η X Z := by
  exact ⟨fun i => extend_distance hd ν i (h.global i),
    fun V v hv i hi => extend_distance hd _ i (h.localAll V v hv i hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single
end
