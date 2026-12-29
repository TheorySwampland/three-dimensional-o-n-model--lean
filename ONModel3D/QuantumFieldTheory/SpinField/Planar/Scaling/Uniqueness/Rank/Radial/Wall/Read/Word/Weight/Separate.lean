module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Weight.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Mass.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Cosine

/-! A single compact separation bound controls both word tables, all
cross edges, and the inverse dipole mean. It is uniform in the reference
radius before passing to the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {n : ℕ}

local notation "rad" => Thermal.Bond.width

open Replica.Weight (Layout Apart Region kernel kernel_symm)
open NonGaussian.Dipole (corr)
open NonGaussian (twoPoint)
open Thermal.Length.Return (Active)

variable {Ω : Finset Site} {w : Ω → ℝ} {q : Fin m → Bool} {b D M C : ℝ}
    {r : Fin m → Site → ℝ} {a : Spacing} {z : Spacing → Spacing}

open Equator.Rigid (Measured)

def Separated (ν : Thermal.Bond.State) (b c D : ℝ) (r : Fin m → Site → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ x y, r i x ≠ 0 → r j y ≠ 0 →
    c ≤ kernel ν b x y ∧ kernel ν b x y ≤ D

private theorem sub_radius (x y : Point 2) :
    QFTInfra.Foundation.radius (x-y) ≤ QFTInfra.Foundation.radius x +
      QFTInfra.Foundation.radius y := by
  change Interaction.radius (x-y) ≤ Interaction.radius x + Interaction.radius y
  rw [Collision.radius_eq_length,Collision.radius_eq_length,Collision.radius_eq_length]
  exact norm_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y)

theorem separated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q) (hg : Valid g) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ j : ℕ, ∀ᶠ i in atTop,
      let s := clock j
      let a := reciprocal (u i) (h.pos i)
      let z := scale ν S f Q hh
      let b := (z a).val * s.val ^ dimension f Q
      Separated ν b c D (price z a (image (dimension f Q) s g)) := by
  obtain ⟨δ,L,hδ,hL,hg'⟩ := geometry hg (dimension f Q)
  obtain ⟨c,D,hc,_,ht⟩ := two hν hS hf hw h hh hδ (add_pos hL hL)
  refine ⟨c,max 1 D,hc,le_max_left ..,fun j => ?_⟩
  filter_upwards [ht j] with i hi
  dsimp only
  intro k l hkl x y hx hy
  obtain ⟨h₁,h₂⟩ := hg' (scale ν S f Q hh) (reciprocal (u i) (h.pos i)) (clock j)
  have h₃ := (sub_radius _ _).trans ((add_le_add (h₁ k x hx) (h₁ l y hy)).trans_eq
    (add_mul L L _).symm)
  have H := hi x y (h₂ _ _ hkl _ _ hx hy) h₃
  unfold kernel
  rw [← sq]
  exact ⟨H.1,H.2.trans (le_max_right ..)⟩

variable {p : Fin 2 → Site → ℝ} {c : ℝ}

theorem Separated.left (h : Separated ν b c D (Fin.append r p)) (hν : Active ν)
    (hD : 1 ≤ D) : Region ν b D (support r) (links ν b) := by
  refine links_region hν hD fun i j hij x hx y hy => ?_
  exact (h (Fin.castAdd 2 i) (Fin.castAdd 2 j) (by simpa using hij) x y
    (by rw [Fin.append_left]; exact hx) (by rw [Fin.append_left]; exact hy)).2

theorem Separated.right (h : Separated ν b c D (Fin.append r p)) (hν : Active ν)
    (hD : 1 ≤ D) : Region ν b D (support p) (links ν b) := by
  refine links_region hν hD fun i j hij x hx y hy => ?_
  exact (h (Fin.natAdd m i) (Fin.natAdd m j) (by simpa using hij) x y
    (by rw [Fin.append_right]; exact hx) (by rw [Fin.append_right]; exact hy)).2

theorem Separated.apart (h : Separated ν b c D (Fin.append r p)) :
    Apart ν b D (⋃ i, support r i) (⋃ i, support p i) := by
  intro x hx y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
  exact (h (Fin.castAdd 2 i) (Fin.natAdd m j) (by
      intro he
      have he' := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at he'
      omega) x y
    (by rw [Fin.append_left]; exact hi) (by rw [Fin.append_right]; exact hj)).2

theorem Separated.lower (h : Separated ν b c D (Fin.append r p))
    (hν : IsFreeBoundaryState betaChi ν) (x : Fin 2 → Ω) (hx : ∀ i, p i (x i).val ≠ 0) :
    c ≤ b^2 * corr ν (letter ![true,false] Ω x) := by
  rw [corr_pair hν,sq]
  exact (h (Fin.natAdd m 0) (Fin.natAdd m 1) (by simp) (x 0).val (x 1).val
    (by rw [Fin.append_right]; exact hx _) (by rw [Fin.append_right]; exact hx _)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
