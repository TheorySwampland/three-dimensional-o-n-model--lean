module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Pinned

/-! Two selected readings at the same site retain their exact
pointwise ratio in any remaining product. Outside the common
domain both selected readings are zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network TreeJet Critical
open Network.Flow.Mark (Space Leg token)
open Selection.Reference (Expansion Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open WordJet (Direction)
open scoped Classical

variable {Ω : Type} [Fintype Ω] {V : Leg → Ω → Direction} {p q : Leg}
    {c : Direction}

theorem product_factor (Q : Model Ω) (h : V p = c • V q) (Y : Space Direction) :
    reader Q V (Y * token Direction p) = c * reader Q V (Y * token Direction q) := by
  rw [reader_apply,reader_apply,map_mul,map_mul,place_token,place_token,h,mul_smul_comm]
  have hh := map_smul (Relay.pairing Q 1) c (place V Y * V q)
  change Q.law (1*(c • (place V Y * V q))) = c * Q.law (1*(place V Y * V q)) at hh
  rw [one_mul,one_mul] at hh
  exact hh

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m s j : ℕ} {U : ℤ → Expansion ℕ A X} {T : Finset Signal.Mark}
    {u v : Signal.Mark}

theorem same_site (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (S : Finset Site) (x : X) (p : Site)
    (hu : u ∈ T) (hv : v ∈ T) (he : u.1 = v.1)
    (h : ∀ z, Lag.Puncture.original mark U s j x u z = c * Lag.Puncture.original mark U s j x v z) :
    Measure.pinned K g mark hb S x p T u = c • Measure.pinned K g mark hb S x p T v := by
  by_cases hs : u.1 ∈ S
  · have ht : v.1 ∈ S := he ▸ hs
    rw [Measure.pinned_of_mem K g mark hb S x p hu hs,
      Measure.pinned_of_mem K g mark hb S x p hv ht]
    funext f
    have ha : (⟨u.1,hs⟩ : ↥S) = ⟨v.1,ht⟩ := Subtype.ext he
    simp only [Pi.smul_apply,smul_eq_mul,ha,h]
  have ht : v.1 ∉ S := he ▸ hs
  rw [Measure.pinned,Measure.pinned,ite_eq_left hu,ite_eq_left hv,
    dite_eq_right hs,dite_eq_right ht,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
