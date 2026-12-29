module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Shell.Negative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Gibbs

/-! The same root that probes the contact shell at unit radius also
reads the vacuum vector at time minus one. Its conditional second
moment bounds the reflected square without a second Gibbs estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Contact (transport patch)
open Plate.Lattice (negative measured square Captured)

def behind (a : Spacing) (W : Ω → ℝ) :=
  transport (Collision.cell a (axisPoint (-1))) W

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {X : ℕ → Table} {F : Entries} {D : ℝ}

theorem Samples.unit_measured (h : Samples b a z X F D) (ha : Vanishing a) (i j : Fin 3) :
    measured b a z (fun k => behind (a k) (X k i j)) (Plate.reading F i j 1) := by
  intro p
  have ht := h.placement ha p.label (p.separated one_pos) i j
  refine ((Complex.continuous_ofReal.tendsto _).comp ht).congr fun k => ?_
  apply congrArg (fun t : ℝ => (t : ℂ))
  dsimp only [Function.comp_apply,entry]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [Plate.Lattice.value,behind,mul_left_comm]

theorem Samples.unit_bound (h : Samples b a z X F D) (ha : Vanishing a) (i j : Fin 3) :
    ∀ᶠ k in atTop, negative (behind (a k) (X k i j)) ∧
      square (b k) (behind (a k) (X k i j)) ≤ D^2 := by
  filter_upwards [h.tests,h.prediction,Contact.negative_patch ha] with k ht hp hn
  let w := X k i j
  let o := Collision.cell (a k) (axisPoint (-1))
  let A := box (innerRadius (a k) 1)
  have hw : ScalarTest A w := ht i j
  have hu : ScalarTest (move o A) (behind (a k) w) := hw.transport o
  have hs : ∀ x ∈ neighborhood (move o A), x 0 < 0 := by
    simpa only [patch,one_smul] using hn
  refine ⟨⟨hu.continuous,move o A,fun x hx => hs x (subset_neighborhood _ hx),hu.support⟩,
    (Plate.Lattice.square_le_project (b k) hs hu.continuous hu.support).trans ?_⟩
  exact (Contact.project_transport_sq (T := A) (b k) o hw.continuous).trans_le (hp i j)

theorem Samples.captured (h : Samples b a z X F D) (hw : Realization S b a z Q)
    (i j : Fin 3) : Captured S Q (Plate.reading F i j 1) 0 D := by
  have he := h.unit_bound hw.fine i j
  refine ⟨b,a,z,_,hw,h.unit_measured hw.fine i j,he.mono (fun _ hk => hk.1),?_⟩
  intro ε hε
  filter_upwards [he] with k hk
  have hz : Plate.Lattice.polynomial (a k) (z k) 0 = 0 := by
    funext σ
    simp [Plate.Lattice.polynomial]
  rw [hz,sub_zero]
  exact hk.2.trans (le_add_of_nonneg_right hε.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root
end
