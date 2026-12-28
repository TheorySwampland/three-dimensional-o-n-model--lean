module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Single
import Mathlib.Topology.GDelta.Basic

/-! In a finite block of consecutive dyadic radii, allow a different
successful offset for every configuration and every precision. The
two orientations can use different subsequences of lattice spacings.
A finite cover selects a single offset on a determining patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter NonGaussian QFTInfra.Foundation
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
  {d L : ℕ} {W : Set (Config 2 (d+d))} {n : ℕ → ℕ}

def Reads (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (X : Config 2 (d+d)) (ε : ℝ) (k : ℕ) : Prop :=
  ∃ᶠ i in atTop, dyadicDifference X (coupling T q u i) _ (hu i) k ≤ ε

def Block (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (d : ℕ) : Prop :=
  ∃ (W : Set (Config 2 (d+d))) (L : ℕ), Sparse.Patch W ∧ ∀ X ∈ W, Away X ∧
    ∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ r : Fin L,
      Reads T q u hu X ε (k+r.val) ∧ Reads T q u hu (positions X) ε (k+r.val)

private theorem single_offset {X : Config 2 (d+d)}
    (h : ∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ r : Fin L,
      Reads T q u hu X ε (k+r.val) ∧ Reads T q u hu (positions X) ε (k+r.val))
    (hn : Tendsto n atTop atTop) :
    ∃ r : Fin L, ∀ ε > (0:ℝ), ∃ᶠ j in atTop,
      Reads T q u hu X ε (n j+r.val) ∧ Reads T q u hu (positions X) ε (n j+r.val) := by
  have he : ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ r : Fin L, ∃ᶠ j in atTop,
      Reads T q u hu X ε (n j+r.val) ∧ Reads T q u hu (positions X) ε (n j+r.val) :=
    (eventually_mem_nhdsWithin.frequently).mono fun ε hε =>
      frequently_exists.mp (hn.eventually (h ε hε)).frequently
  obtain ⟨r,hr⟩ := frequently_exists.mp he
  refine ⟨r,fun ε hε => ?_⟩
  obtain ⟨δ,hd,hl⟩ := (hr.and_eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε))).exists
  exact hd.mono fun _ hj =>
    ⟨hj.1.mono fun _ hi => hi.trans (le_of_lt hl),hj.2.mono fun _ hi => hi.trans (le_of_lt hl)⟩

private theorem patch_cover (hw : Sparse.Patch W) (F : Fin L → Set (Config 2 (d+d)))
    (hsub : ∀ r, F r ⊆ W) (h : W ⊆ ⋃ r, F r) : ∃ r, Sparse.Patch (F r) := by
  obtain ⟨hi,x,_,hx⟩ := hw
  by_contra hbad
  have he : ∀ r, IsNowhereDense (F r) := by
    intro r
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (interior_subset hy) _ isOpen_interior hy
    exact hbad ⟨r,fun _ ha => hi _ (hsub r ha),z,hi z (hsub r hz'),
      mem_interior_iff_mem_nhds.mp hz⟩
  have hx' : x ∈ interior (closure W) := mem_interior_iff_mem_nhds.mpr hx
  exact Set.notMem_empty x ((IsNowhereDense.iUnion he).mono h ▸ hx')

theorem Block.select (h : Block T q u hu d) (hn : Tendsto n atTop atTop) :
    ∃ (r : ℕ) (V : Set (Config 2 (d+d))), Sparse.Patch V ∧ ∀ X ∈ V, Away X ∧
      ∀ ε > (0:ℝ), ∃ᶠ j in atTop,
        Reads T q u hu X ε (n j+r) ∧ Reads T q u hu (positions X) ε (n j+r) := by
  obtain ⟨W,L,hw,h⟩ := h
  let F := fun r : Fin L => {X : Config 2 (d+d) | X ∈ W ∧ ∀ ε > (0:ℝ), ∃ᶠ j in atTop,
    Reads T q u hu X ε (n j+r.val) ∧ Reads T q u hu (positions X) ε (n j+r.val)}
  have hc : W ⊆ ⋃ r, F r := by
    intro X hx
    obtain ⟨r,hr⟩ := single_offset (h X hx).2 hn
    exact Set.mem_iUnion.mpr ⟨r,hx,hr⟩
  obtain ⟨r,hr⟩ := patch_cover hw F (fun _ _ hx => hx.1) hc
  exact ⟨r.val,F r,hr,fun X hx => ⟨(h X hx.1).1,hx.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
end
