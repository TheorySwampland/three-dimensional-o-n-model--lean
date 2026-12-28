module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Laplacian

/-!
# Removal of the two types of magnetic singularities

At the preimage of infinity the bound is already subcritical.
At the position of the first insertion the physical degree bound
is less than four. The translated Ward identity then supplies the
harmonicity needed by the Newton expansion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

open Grading

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    {A : Grading.Action W} {R : Grading.Action V} {B : Form V}
    {d δ : ℝ} {m j : ℕ} {w : W} {v : V}
open Multipole

variable {S : Finset Space} {F : Space → W →ₗ[ℝ] ℝ} {a : Space}

/-- The first alternative is the distant pole, the second is the
short-distance collision. All tests are on the translated response. -/
def Puncture (A : Grading.Action W) (R : Grading.Action V) (B : Form V)
    (w : W) (d δ : ℝ) (f : Space → ℝ) (a : Space) : Prop :=
  OrderAt f a (δ-1/2) ∨
    (OrderAt f a (3+δ) ∧ Multipole.Tests A R B w d δ (fun x => f (a+x)))

theorem growth_at_collision (hδ : 1/2 < δ) (hδ' : δ < 1)
    (hl : A.laplace w = 0) (hw : Ward A S F)
    (hsm : ∀ x ∉ S, ContDiffAt ℝ 2 (fun z => F z w) x)
    (hg : OrderAt (fun z => F z w) a (3+δ)) :
    ∃ r, Multipole.Growth (fun z => F (a+z) w) r (3+δ) := by
  obtain ⟨r,C,hr,hC,hh⟩ := hg.radius S
  have h₁ (z : Space) (hz : 0 < ‖z‖) (hu : ‖z‖ < 2*r) :
      ContDiffAt ℝ 2 (fun t => F (a+t) w) z :=
    (hsm _ (hh z hz hu).1).comp z (contDiffAt_const.add contDiffAt_id)
  refine ⟨r,⟨hr,h₁,?_⟩,by linarith,by linarith,C,hC,?_⟩
  · intro z hz hu
    have ht : ‖z‖ < 2*r := by linarith
    exact shifted_laplacian hl hw (hh z hz ht).1 (h₁ z hz ht)
  exact fun z hz hu => (hh z hz (by linarith)).2

theorem Puncture.small (hc : Puncture A R B w d δ (fun z => F z w) a)
    (hf : Floor R) (hb : R.Radial B) (h : R.Law) (hδ : 1/2 < δ) (hδ' : δ < 1)
    (he : Endpoint m d) (hs : A.Spin m w) (hl : A.laplace w = 0) (hw : Ward A S F)
    (hsm : ∀ x ∉ S, ContDiffAt ℝ 2 (fun z => F z w) x) :
    SmallAt (fun t => |F t w|) a := by
  rcases hc with h₁|⟨h₁,h₂⟩
  · exact h₁.small (by linarith)
  obtain ⟨r,hr⟩ := growth_at_collision hδ hδ' hl hw hsm h₁
  exact SmallAt.of_shift (hr.small ((h₂.capture hb h).silent hf hb h hδ hδ' he hs))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
