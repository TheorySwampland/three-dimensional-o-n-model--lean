module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Product

/-! The charged sector is absent from the chart calculation. All
normalization factors are attached to the physical magnetic tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole

open Critical
open QFTInfra.Foundation hiding radius
open Critical.Interaction (radius)
open Collision.Mirror (point point_apply reflect reflect_apply point_involutive reflect_involutive)
open Planar.Recovery.Layer.Match.Sphere.Reflection
  (axis chart half place_apply shifted_good kelvin_pole chart_kelvin radius_axis)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts placeTest placeTest_apply Valid)
open UniqueCFT.Kelvin (Good inv)
open Equator.Quiet.Level (swapPoint swapTest swapTest_support swapPoint_zero swapTest_compact)
open UniqueCFT (OrderedTest)
open UniqueCFT.GNS.Spectrum.Wick (shiftWord)

variable {Δ s t : ℝ} {f : RealTest} {n : ℕ}

open MeasureTheory
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window (Block)
open Uniqueness.Rank.Radial.Wall (RealizesRow)
open Uniqueness.Rank.Radial.Wall.Read (block block_value pull gain)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace

variable {m : ℕ} {Q : FieldLaw 2}

open Stress.Shear.Net.Window (radial raw radial_eq interior_of_valid radial_inner)
open Planar.Recovery.Layer.Match.Sphere.Reflection (one)

def row (Q : FieldLaw 2) (l : Fin n → Fin 2) (f : Fin n → RealTest) : Row :=
  block Q ⟨n,l,f⟩

theorem chart_pair (hc : Stress.ConformalLaw Q Δ)
    {f : Fin n → RealTest} {g : Fin m → RealTest}
    (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (hf : ∀ i, Forward (f i)) (hg : ∀ i, Forward (g i)) :
    Row.pair Q (row Q l (outside ∘ f)) (row Q k (inside Δ ∘ g)) =
      Row.pair Q (row Q l (reflect 0 ∘ facing Δ ∘ f))
        (row Q k (advance 1 ∘ facing Δ ∘ g)) := by
  have h₁ : (row Q l (outside ∘ f)).good := fun i => (hf i).before
  have h₂ : (row Q k (inside Δ ∘ g)).good := fun i => (hg i).incoming Δ
  have h₃ : ((row Q l (outside ∘ f)).move Δ Planar.Recovery.Layer.Match.Sphere.Reflection.one axis).good :=
    fun i => shifted_good Δ ((hf i).before.1) (hf i).avoids
  have h₄ : ((row Q k (inside Δ ∘ g)).move Δ Planar.Recovery.Layer.Match.Sphere.Reflection.one axis).good :=
    fun i => shifted_good Δ ((hg i).incoming Δ).1
      (kelvin_pole (hg i).before (hg i).avoids)
  rw [Row.pair_move hc h₁.compact h₂.compact Planar.Recovery.Layer.Match.Sphere.Reflection.one axis,Row.pair_invert hc h₃ h₄]
  change Row.pair Q
    (row Q l (kelvin Δ ∘ placeTest Δ Planar.Recovery.Layer.Match.Sphere.Reflection.one axis ∘ outside ∘ f))
    (row Q k (kelvin Δ ∘ placeTest Δ Planar.Recovery.Layer.Match.Sphere.Reflection.one axis ∘ inside Δ ∘ g)) = _
  have he₁ : kelvin Δ ∘ placeTest Δ Planar.Recovery.Layer.Match.Sphere.Reflection.one axis ∘ outside ∘ f =
      reflect 0 ∘ facing Δ ∘ f := by
    funext i
    simp only [Function.comp_apply,axis,advance_place]
    exact transfer_outside Δ (hf i).after
  have he₂ : kelvin Δ ∘ placeTest Δ Planar.Recovery.Layer.Match.Sphere.Reflection.one axis ∘ inside Δ ∘ g =
      advance 1 ∘ facing Δ ∘ g := by
    funext i
    simp only [Function.comp_apply,axis,advance_place]
    exact transfer_inside Δ (hg i).after (hg i).before (hg i).avoids
  rw [he₁,he₂]

theorem gram (hc : Stress.ConformalLaw Q Δ)
    (hw : Collision.HasProducts (normalizedLaw Q))
    (hk : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q))
    (hK : (magneticExtension (normalizedKernel Q)).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) (u : OrderedTest n) (v : OrderedTest m) :
    ⟪Stress.Multiple.Expansion.Window.window (magneticExtension (normalizedKernel Q)) Δ l (image Δ u),
      Stress.Multiple.Expansion.Window.window (magneticExtension (normalizedKernel Q)) Δ k (image Δ v)⟫_ℝ =
    Row.pair Q (row Q l (reflect 0 ∘ facing Δ ∘ source u))
      (row Q k (advance 1 ∘ facing Δ ∘ source v)) := by
  let a : Block := ⟨n,l,image Δ u⟩
  let b : Block := ⟨m,k,image Δ v⟩
  have ha : a.valid := valid Δ u
  have hb : b.valid := valid Δ v
  rw [← chart_pair hc l k (forward u) (forward v),← radial_eq hK ha,← radial_eq hK hb,
    radial_inner hw hk hK (interior_of_valid ha) (interior_of_valid hb),
    ← (pull Q).inner_map_map,RealizesRow.inner (block_value hw _) (block_value hw _)]
  change Row.pair Q (((row Q l (outside ∘ source u)).invert Δ).invert Δ)
    (row Q k (inside Δ ∘ source v)) = _
  rw [Row.invert_invert (X := row Q l (outside ∘ source u)) (fun i => (forward u i).before)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole
end
