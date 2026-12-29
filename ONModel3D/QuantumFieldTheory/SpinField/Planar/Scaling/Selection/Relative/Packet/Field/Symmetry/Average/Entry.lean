module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average.Word

/-! Pull the measured response of one event through an
orthogonal field transformation. The origin replacement only
requires integrability of its signed coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference Meet MeasureTheory Filter Stress
open Meet.Restart.Tagged
open Meet.Restart.Tagged.Omit (transform)
open Meet.Reading
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ : ℝ}
    {φ : Group3 →* Equiv.Perm A} {W : Reader A}
    {V : Field 2 → A → ℝ} {H : Field 2 → ℝ}

namespace Symmetry

private theorem weighted (W : Reader A) (hH : Integrable H μ.toMeasure)
    (S : Finset Site) (x : ↥S → A) (s : Finset ↥S) :
    Integrable (fun ω => H ω * ∏ i ∈ s, (W.sensor.read ω i.val).mass (x i)) μ.toMeasure := by
  have hm : Measurable (fun ω => ∏ i ∈ s, (W.sensor.read ω i.val).mass (x i)) :=
    Finset.measurable_prod _ fun i _ => W.sensor.measurable i.val (x i)
  refine hH.norm.mono' (hH.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (.of_forall fun ω => ?_)
  rw [norm_mul,Real.norm_of_nonneg
    (Finset.prod_nonneg fun (i : ↥S) _ => ((W.sensor.read ω i.val).positive (x i)).le)]
  exact mul_le_of_le_one_right (norm_nonneg (H ω)) (Finset.prod_le_one₀
    (fun (i : ↥S) _ => ((W.sensor.read ω i.val).positive (x i)).le)
    fun (i : ↥S) _ => (W.sensor.read ω i.val).le_one (x i))

theorem entry (W : Reader A) (hH : Integrable H μ.toMeasure)
    (hV : ∀ b, Integrable (fun ω => V ω b) μ.toMeasure) (S : Finset Site)
    (hs : 0 ∈ S) (x : ↥S → A) :
    Integrable (fun ω => H ω * probability W S x ω + inserted W V S hs x ω) μ.toMeasure :=
  (weighted W hH S x Finset.univ).add
    (weighted W (hV (x ⟨0,hs⟩)) S x (Finset.univ.erase ⟨0,hs⟩))

end Symmetry

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q : Letters A} {F : Hilbert q}

theorem Report.pull (hr : Report μ W F H V)
    (U : Restart.Layer.Cubic Group3 K q)
    (hs : ∀ g, U.site g = site g.1) (hl : ∀ g, U.letter g = φ g)
    (hμ : ConformalLaw μ Δ) (ho : Critical.Interaction.OrthogonalLaw μ) (hw : Symmetry.Almost φ μ W)
    (hH : Integrable H μ.toMeasure) (hV : ∀ b, Integrable (fun ω => V ω b) μ.toMeasure)
    (g : Group3) :
    Report μ W (U.operator g F) (H ∘ transform g) (Symmetry.pull φ g V) := by
  intro S hS x
  let T := Symmetry.turn g S
  let y := Symmetry.wordMap φ g x
  let hT := Symmetry.center g hS
  have hm := transform_ae hμ ho g
  have hi := Symmetry.entry W hH hV T hT y
  have ht := integral_map hm.measurable.aemeasurable
    (f := fun ω => H ω * probability W T y ω + inserted W V T hT y ω)
    (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at ht
  rw [Symmetry.inner_operator U hs hl,hr _ hT]
  refine ht.trans (integral_congr_ae ?_)
  filter_upwards [hw.column g x,hw.replace V g hS x] with ω h₁ h₂
  exact congrArg₂ (· + ·) (congrArg (H (transform g ω) * ·) h₁) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
