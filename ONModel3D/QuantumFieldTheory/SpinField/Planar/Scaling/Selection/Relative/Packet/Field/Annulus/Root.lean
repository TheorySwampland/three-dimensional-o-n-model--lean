module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Root.Replacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The annular prediction error can affect only one
observation. A single signed kernel on the larger strict subcell
represents its effect on all finite events simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Reference MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Smooth.Exterior (core information information_mono)
open Recovery.Strong.Magnetic (info info_le le_exterior)
open Critical.Interaction (radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {W : Reader A} {a δ u : ℝ}
    {x : Point 2} {H Y : Field 2 → ℝ}

theorem root (_ha : 0 < a) (hu : a + 2*δ < u) (hub : u < 1/2) (hd : 0 < δ)
    (hx : ‖x‖ ≤ 1/2) (hw : Inside W a)
    (hH : Measurable[info (within x δ)] H) (hY : Measurable[info (band x δ)] Y)
    (hB : ∃ C, ∀ ω, |H ω| ≤ C) (hC : ∃ C, ∀ ω, |Y ω| ≤ C)
    (hp : ∀ Z : Field 2 → ℝ, Measurable[info (beyond x δ)] Z → (∃ C, ∀ ω, |Z ω| ≤ C) →
      (∫ ω, Y ω * Z ω ∂μ.toMeasure) = ∫ ω, H ω * Z ω ∂μ.toMeasure) :
    ∃ V : Field 2 → A → ℝ,
      (∀ b, Measurable[information (core u)] fun ω => V ω b) ∧
      (∀ ω, ∑ b, V ω b = 0) ∧
      (∀ ω, Variation V ω ≤ 2 * |H ω - Y ω|) ∧
      ∀ (S : Finset Site) (hs : 0 ∈ S) (w : ↥S → A),
        (∫ ω, H ω * probability W S w ω ∂μ.toMeasure) =
          ∫ ω, Y ω * probability W S w ω + inserted W V S hs w ω ∂μ.toMeasure := by
  by_cases ht : ‖x‖ ≤ a + δ
  · refine ⟨Root.correction W H Y,?_,Root.centered W H Y,Root.cost W H Y,?_⟩
    · intro b
      have h₁ := hH.mono ((le_exterior _).trans
        (information_mono (within_inside hu hd ht))) le_rfl
      have h₂ := hY.mono ((le_exterior _).trans
        (information_mono (band_inside hu ht))) le_rfl
      have hm : core a ⊆ core u := fun _ h => le_trans h (by linarith only [hu,hd] : a ≤ u)
      exact (h₁.sub h₂).mul (((hw b).mono (information_mono hm) le_rfl).sub measurable_const)
    intro S hs w
    refine Root.replace W (hH.mono (info_le _) le_rfl) (hY.mono (info_le _) le_rfl)
      hB hC S hs w ?_
    have he := Root.exterior (x := x) (δ := δ) hw S w
      (Finset.univ.erase (⟨0,hs⟩ : ↥S)) (fun i hi =>
        separated hu hub hd hx (fun hz => (Finset.mem_erase.mp hi).1 (Subtype.ext hz)))
    exact hp (Root.rest W S hs w) he.1 ⟨1,he.2⟩
  refine ⟨0,fun _ => measurable_const,fun _ => Finset.sum_const_zero,?_,?_⟩
  · intro ω
    simp only [Variation,Pi.zero_apply,abs_zero,Finset.sum_const_zero]
    positivity
  intro S hs w
  have he := Root.exterior (x := x) (δ := δ) hw S w Finset.univ (fun i _ => by
    by_cases h : i.val = 0
    · rw [h,map_zero,zero_sub,norm_neg]
      exact (lt_of_not_ge ht).le
    exact separated hu hub hd hx h)
  simp only [inserted,Pi.zero_apply,zero_mul,add_zero]
  exact (hp (probability W S w) he.1 ⟨1,he.2⟩).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
