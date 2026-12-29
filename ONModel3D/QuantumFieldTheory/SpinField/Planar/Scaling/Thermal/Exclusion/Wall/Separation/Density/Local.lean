module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Approximation

/-! Place the small source two plate heights below the cut. Its
entire support then remains one plate height below the cut, including
when the central reading reaches the edge of its allowed box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics
open Selection.Threshold (Fiber level)
open Detection.Mixing (RegularHeat multiplier multiplier_pos borel)
open Detection.Positive.Cross (Space)
open Detection.Positive.Transfer (plane)
open Delete.Exterior (Motion)
open Stress.Fixed (IsBoundedObservable)
open Stiffness.Markov (lower)
open scoped Topology

variable {P : Fiber} {ι : Type*} {l : Filter ι} {C : Detection.Positive.Cross.Frame P l}
    [CompleteSpace P.E] {t : ℝ} {S : Motion P} {Y : ι → Reading} {y : P.E}
    {N p : ι → ℕ}

/-- Each term is a bounded reading in a translated box. The bound
can depend on the actual lattice and on the energy mode. -/
def Local (l : Filter ι) (p : ι → ℕ) (Z : ι → Reading) : Prop :=
  ∀ᶠ i in l, ∃ X : Reading, IsBoundedObservable X ∧ DependsOn X (box (p i) : Set Site) ∧
    Z i = behind (p i+p i) X

theorem Local.support {Z : ι → Reading} (h : Local l p Z) :
    ∀ᶠ i in l, IsBoundedObservable (Z i) ∧ DependsOn (Z i) (lower 2 (-(p i:ℤ))) := by
  filter_upwards [h] with i hi
  obtain ⟨X,hX,hx,he⟩ := hi
  rw [he]
  refine ⟨behind_bounded hX _,?_⟩
  simpa only [Nat.cast_add,sub_add_eq_sub_sub,sub_self,zero_sub] using
    behind_local hx (p i+p i)

theorem local_modes (h : Motion.Plates C S N) (ht : 0 < t) :
    Modes C S t (Local l (fun i => ⌊t*N i⌋₊)) := by
  classical
  intro e x hx δ hδ
  let p := fun i => ⌊t*N i⌋₊
  let y := S.terminal (2*t) x
  let good (i : ι) (X : Reading) : Prop := IsBoundedObservable X ∧
    DependsOn X (box (p i) : Set Site) ∧ dist (borel (p i+p i) X) (C.lift i y) < δ
  have he : ∀ᶠ i in l, ∃ X, good i X := by
    have hu := h t ht e ((multiplier 1 e)⁻¹ • x)
      ((level P.heat e).smul_mem _ hx) δ hδ
    rw [smul_inv_smul₀ (multiplier_pos 1 e).ne'] at hu
    filter_upwards [hu] with i hi
    obtain ⟨X,hX,hx,hb⟩ := hi
    exact ⟨X,hX,hx,(le_add_of_nonneg_left dist_nonneg).trans_lt hb⟩
  let Z := fun i => if h : ∃ X, good i X then h.choose else 0
  have hz : ∀ᶠ i in l, good i (Z i) := he.mono fun i hi => by
    rw [show Z i = hi.choose by simp [Z,hi]]
    exact hi.choose_spec
  refine ⟨fun i => behind (p i+p i) (Z i),fun i => borel (p i+p i) (Z i),
    hz.mono (fun i hi => ⟨_,hi.1,hi.2.1,rfl⟩),?_⟩
  exact hz.mono fun i hi => ⟨behind_ae hi.1 _,hi.2.2⟩

theorem Represents.local_approximation (hy : Represents C Y y)
    (hh : RegularHeat P) (ht : 0 < t) (hp : Motion.Plates C S N) :
    Approximates l Y (Local l (fun i => ⌊t*N i⌋₊)) :=
  hy.approximate hh ht (local_modes hp ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
