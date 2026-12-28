module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Field

/-! Block fields on the original spin configuration. Writing one tile
changes precisely its coordinates and all exteriors are represented on
the same measurable space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

def region (c : Site) (L : ℕ) (V : Finset Site) : Finset Site :=
  V.biUnion (tile c L)

def spins (c : Site) (L : ℕ) : Probe.Blocks (SpinConfiguration 2) where
  agree v σ τ := ∀ x ∈ tile c L v, σ x = τ x
  equiv v := ⟨fun _ _ _ => rfl,fun h x hx => (h x hx).symm,
    fun h k x hx => (h x hx).trans (k x hx)⟩
  write v σ τ x := if x ∈ tile c L v then τ x else σ x
  measurable v σ := Measurable.of_eval fun x => by
    by_cases hx : x ∈ tile c L v
    · simp only [ite_eq_left hx]
      exact measurable_pi_apply x
    · simp only [ite_eq_right hx]
      exact measurable_const
  same v σ τ x hx := ite_eq_left hx
  other v σ τ u hu x hx :=
    ite_eq_right fun h => hu (tile_unique hx h)
  depends v σ τ ρ h := by
    funext x
    by_cases hx : x ∈ tile c L v
    · simp only [ite_eq_left hx,h x hx]
    · simp only [ite_eq_right hx]

variable {c v x : Site} {L : ℕ} {V U : Finset Site} {σ τ : SpinConfiguration 2}

theorem mem_region : x ∈ region c L V ↔ index c L x ∈ V := by
  rw [region,Finset.mem_biUnion]
  exact ⟨by
    rintro ⟨v,hv,hx⟩
    exact (mem_tile.mp hx).symm ▸ hv,fun h => ⟨_,h,index_mem c L x⟩⟩

theorem tile_subset (hv : v ∈ V) : tile c L v ⊆ region c L V :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨_,hv,hx⟩

theorem region_mono (h : U ⊆ V) : region c L U ⊆ region c L V :=
  fun _ hx => mem_region.mpr (h (mem_region.mp hx))

theorem fixed_iff :
    (spins c L).fixed V σ τ ↔ ∀ x ∉ region c L V, σ x = τ x := by
  constructor
  · intro h x hx
    exact h _ (mt mem_region.mpr hx) x (index_mem c L x)
  intro h v hv x hx
  exact h x fun h' => hv ((mem_tile.mp hx) ▸ mem_region.mp h')

theorem uses_iff {F : Observable} :
    (spins c L).uses V F ↔ DependsOn F (region c L V : Set Site) := by
  constructor
  · intro h σ τ he
    exact h σ τ fun _ hv x hx => he x (tile_subset hv hx)
  intro h σ τ he
  exact h fun x hx => he _ (mem_region.mp hx) x (index_mem c L x)

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
