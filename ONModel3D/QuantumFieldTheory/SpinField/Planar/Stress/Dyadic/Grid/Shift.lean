module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedParity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build

/-! # A translated root without changing the finite input law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

/-- Translate the observed spin coordinates while retaining the relative
geometry and the reference law of the finite report. -/
def Table.translate {I : Type} (T : Table I) (u : Site) : Table I where
  root := T.root
  pos := T.pos
  signal i σ := T.signal i (moveSpin u σ)
  velocity i b j σ := T.velocity i b j (moveSpin u σ)

variable {I Ω : Type} [MeasurableSpace Ω] {T : Table I} {ν : Law}
    {D : Ω → Table I} {k r s : ℕ} {ℓ M : ℝ} {u : Site}

theorem MeasurablePlan.translate (h : MeasurablePlan M D) (u : Site) :
    MeasurablePlan M (fun ω => (D ω).translate u) where
  pos := h.pos
  cutoff := h.cutoff
  signal i := (h.signal i).comp
    (measurable_fst.prodMk ((Posterior.shift u).measurable.comp measurable_snd))
  velocity i b j := (h.velocity i b j).comp
    (measurable_fst.prodMk ((Posterior.shift u).measurable.comp measurable_snd))

theorem matches_translate (T : Table I) (u : Site) :
    Posterior.Matches (T.translate u) T (Equiv.refl _) (Posterior.shift u) (fun _ => 1) :=
  Posterior.matches_shift u _ rfl (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem Window.channel_shift (W : Window) {ν : Law}
    {k ℓ a : ℝ} {g : SpinGroup 3} {z : Point 2} {b : Option Posterior.Axis}
    (hw : ∀ x, W.weight ν k ℓ g a z b x ≠ 0 → x ∈ box r)
    (hu : u ∈ box s) (j : Fin 2) :
    (fun σ => W.channel ν r k ℓ g a z b j (moveSpin u σ)) =
      W.channel ν (r + s) k ℓ g a (z + embed u) b j := by
  have hw' (x) (hx : W.weight ν k ℓ g a (z + embed u) b x ≠ 0) : x ∈ box (r + s) := by
    have he := W.weight_translate ν k ℓ g a (z + embed u) b u (x - u)
    rw [add_sub_cancel_right, add_sub_cancel] at he
    have ht := hw (x - u) (he.trans_ne hx)
    rw [mem_box_norm, Nat.cast_add]
    exact (norm_le_norm_sub_add x u).trans (add_le_add (mem_box_norm.mp ht) (mem_box_norm.mp hu))
  funext σ
  have he := W.channel_translate (u := u) hw' (by rw [add_sub_cancel_right]; exact hw) j σ
  rwa [add_sub_cancel_right] at he

theorem Net.regular_translate (W : Window) (H : Marks)
    (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ)
    (hM : 1 ≤ M) (hu : u ∈ box s) (ω : Net.Public H) :
    Regular ν (Net.reach ℓ M + s) (Signal.rate (Net.variancePrice W k))
      (max 2 (Net.variancePrice W k)) ((Net.table W ν H k ℓ M ω).translate u) := by
  have he (i : Net.Index k M) (b : Option Posterior.Axis) (j : Fin 2) :=
    W.channel_shift (fun _ => Net.weight_mem W ν hk hℓ hM ω.1 ω.2.1 i (H.height ω.2.2 i) b) hu j
  refine ⟨(Net.regular_table W H hν hk hℓ M ω).center, ?_, ?_, ?_⟩
  · intro v
    simp only [Table.translate, Net.table, he]
    exact Signal.field_dependsOn _ _ _
  · intro μ hμ v
    simp only [Table.translate, Net.table, he]
    exact W.controlled_channel hν hk hℓ (H.range _ v.1).2 hμ _ _ _ _
  · intro i b j
    simp only [Table.translate, Net.table, he]
    exact W.controlled_channel hν hk hℓ (H.range _ i).2 (Or.inl rfl) _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
