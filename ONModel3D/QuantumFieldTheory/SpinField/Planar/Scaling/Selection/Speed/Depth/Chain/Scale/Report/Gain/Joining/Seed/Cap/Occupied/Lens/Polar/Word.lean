module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar.Image

/-! The radial vector agrees with the ordered physical state of each
separated word, with exactly one rescaled unit for each leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar

open Network Network.Flow
open Network.Flow.Mark (Leg token)
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion
open Mobius.Table (monic monic_word state_enum Clean)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {K : Kernel 2} {δ : ℝ} {n : ℕ}

theorem image_word (hK : (magneticExtension K).IsConformal (fun _ => δ))
    (v : Fin n → Leg) (hi : Function.Injective fun i => (v i).1)
    (hz : ∀ i, (v i).1 ≠ 0) (hr : ∀ i, QFTInfra.Foundation.radius (v i).1 < 2) :
    image K δ (∏ i, token ℝ (v i)) = (∏ i, ((v i).2.1.val/2)^δ) •
      Radial.state (magneticExtension K) δ (fun i => (v i).2.2)
        (fun i => (1/2:ℝ) • (v i).1) := by
  obtain ⟨s,e,he,hs,hv⟩ := monic_word (fun i => (v i).2.2) (half_injective (v := v) hi)
  change Mobius.Table.state K δ (unitTable δ _) = _
  rw [unit_word,map_smul,he,← state_enum hK (e := e) (fun z h => ?_) hs]
  · simp only [hv]
  obtain ⟨i,hh⟩ := e.surjective ⟨z,h⟩
  have he' := hv i
  rw [hh] at he'
  change z = _ at he'
  rw [he']
  exact half_inner (hz i) (hr i)

def supported : Submodule ℝ (Mark.Space ℝ) :=
  Submodule.span ℝ {x | ∃ (n : ℕ) (v : Fin n → Leg),
    Function.Injective (fun i => (v i).1) ∧ (∀ i, (v i).1 ≠ 0) ∧
      (∀ i, QFTInfra.Foundation.radius (v i).1 < 2) ∧ (∏ i, token ℝ (v i)) = x}

theorem clean_unit {x : Mark.Space ℝ} (hx : x ∈ supported) (δ : ℝ) :
    unitTable δ x ∈ Clean (Mobius.Inner 0 1) := by
  refine Submodule.span_induction (p := fun y _ => unitTable δ y ∈ Clean (Mobius.Inner 0 1))
    ?_ (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun a _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ a ha) hx
  rintro _ ⟨n,v,hi,hz,hr,rfl⟩
  rw [unit_word]
  exact Submodule.smul_mem _ _ (Mobius.Table.clean_monic _ (half_injective (v := v) hi)
    (fun i => half_inner (hz i) (hr i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar
end
