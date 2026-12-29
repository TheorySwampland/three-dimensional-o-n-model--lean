module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Kernel.Two

/-! # Charged readings on a common separated support

The angular expansion contains finitely many real magnetic components.
The compact set and the finite comparison constant are chosen before
the radial clock is sampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter NonGaussian MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Stress.Geometry (radius_smul continuous_radius radius_neg)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {δ L : ℝ}

open Kernel
open Thermal.Heat.Sign (coefficient read_eq)
open NonGaussian.Dipole (corr)

/-- Uniform price of an arbitrary fixed charge list. The words may
move together with the mesh within the compact physical region. -/
theorem charged
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q)
    (hδ : 0 < δ) (hL : 0 < L) {m : ℕ} (q : Fin m → Bool) :
    ∃ C > (0:ℝ), ∀ j : ℕ, ∀ᶠ i in atTop,
      let s := clock j
      let a := reciprocal (u i) (h.pos i)
      let b := (scale ν S f Q hh a).val * s.val ^ dimension f Q
      ∀ x : Fin m → Site, (∀ l, radius (Stress.position a (x l)) ≤ L*s.val) →
      (∀ k l, k ≠ l → δ*s.val ≤ radius (Stress.position a (x k) - Stress.position a (x l))) →
      b ^ m * corr ν (Thermal.Heat.Sign.charge q x) ≤ C := by
  let F (z : Config 2 m) := ∑ l, coefficient q l * normalizedKernel Q m l z
  have hf' : ContinuousOn F (region m δ L) :=
    continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (continuous_component hν hS hf h hδ l)
  obtain ⟨B,hB⟩ := (compact δ hL m).bddAbove_image hf'
  let C := |B|+1
  have hu (x) (hx : x ∈ region m δ L) : F x ∈ Set.Iio C :=
    (hB (Set.mem_image_of_mem F hx)).trans_lt ((le_abs_self B).trans_lt (lt_add_one _))
  refine ⟨C,by unfold C; positivity,?_⟩
  let a i := reciprocal (u i) (h.pos i)
  let b j i := (scale ν S f Q hh (a i)).val * (clock j).val ^ dimension f Q
  let d j i (x : Fin m → Site) := normalize (clock j) (Stress.position (a i) ∘ x)
  let g j i (x : Fin m → Site) := b j i ^ m * corr ν (Thermal.Heat.Sign.charge q x)
  have hd : ∀ j, ∀ᶠ i in atTop, ∀ x, d j i x ∈ region m δ L → g j i x ∈ Set.Iio C := by
    refine uniform hL isOpen_Iio hu ?_
    intro j k hk x z hz ht
    have h₁ (l : Fin m → Fin 2) := (component hν hS hf hw h hh (clock j) hk l
      (injective hδ hz) (x := x) ht).const_mul (coefficient q l)
    refine (tendsto_finsetSum _ fun l _ => h₁ l).congr fun i => ?_
    change _ = b j (k i) ^ m * NonGaussian.Bridge.Arm.readCharge ν (Thermal.Heat.Sign.charge q (x i))
    rw [read_eq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  intro j
  filter_upwards [hd j] with i hi
  dsimp only
  intro x hb hs
  exact le_of_lt (hi x (Kernel.mem _ hb hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
