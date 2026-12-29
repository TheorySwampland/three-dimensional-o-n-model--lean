module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Split

/-! Returning one translated block to its starting position along a
sequence of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open Stress.Fixed.Shell.Slide.Group
open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

variable {a q : Arm} {k : Fin 3}
  {n r d : ℕ → ℕ} {u : ℕ → ℤ} {B : ℕ → Arm → Block} {Z : ℕ → Observable}

def Vanishes (θ : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (SpinConfiguration 2))
    (Z : ℕ → Observable) (B : ℕ → Arm → Block) : Prop :=
  Tendsto (fun j => raw (μ j) (Z j) (word (θ j) (μ j) (B j))) atTop (𝓝 0)

/-- Return the singled-out arm, allowing arbitrary terminal shifts in
the full interval and simultaneous motions already made by the other arms. -/
theorem step (hν : ∀ j, Row (θ j) (μ j)) (hm : MixedBound)
    (ht : Trial θ μ n r Z) (hik : q.1 ≠ k)
    (hd : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (d j : ℝ))
    (hs : ∀ᶠ j in atTop, Split (n j) (d j) a q (u j) (B j))
    (he : ∀ t : ℕ → ℕ, (∀ᶠ j in atTop, 10 * n j ≤ t j ∧ t j ≤ 11 * n j) →
      Vanishes θ μ Z (fun j => slide (B j) a k (t j))) :
    Vanishes θ μ Z B := by
  let X (j : ℕ) : Observable := fun σ => Z j σ * word (θ j) (μ j) (rest a (B j)) σ
  let Y (j : ℕ) : Observable := value (θ j) (μ j) (B j a)
  have hX (j : ℕ) : IsBoundedObservable (X j) :=
    .of_continuous ((ht.continuous j).mul (continuous_word _ _))
  have hY (j : ℕ) : IsBoundedObservable (Y j) :=
    .of_continuous (continuous_value (B j a) _)
  have hfin (j : ℕ) : ∃ A T : Finset Site,
      DependsOn (X j) (A : Set Site) ∧ DependsOn (Y j) (T : Set Site) := by
    obtain ⟨S,hS⟩ := finite_word (μ j) (rest a (B j))
    refine ⟨box (r j) ∪ S,(B j a).sites,?_,depends_value (B j a) (μ j)⟩
    rw [Finset.coe_union]
    intro σ τ hh
    exact congrArg₂ (· * ·) ((ht.support j).mono Set.subset_union_left hh)
      (hS.mono Set.subset_union_right hh)
  have hret : Tendsto (fun j => raw (μ j) (X j) (Y j)) atTop (𝓝 0) := by
    refine return_signed hν ht.large q hik X Y hX hY hfin (u := u) hd ?_ ?_ ?_ ?_
    · filter_upwards [hs,small_div ht.large ht.small (by decide : 0 < 4)] with j hj hrj
      exact Split.residual_depends hj _ (ht.support j) hrj.le
    · exact hs.mono fun j hj => Split.moving_depends hj _
    · obtain ⟨C,hC,h₁⟩ := uniform hν hm ht hd (B := fun j => rest a (B j))
        (h := fun j => sign q (u j - d j)) (i := q.1) (b := !q.2) (L := Unit)
        (hs.mono fun _ hj => hj.residual_frame)
      obtain ⟨D,hD,h₂⟩ := uniform hν hm ht hd (B := fun j => one a (B j))
        (h := fun j => sign q (u j + d j)) (i := q.1) (b := q.2) (L := Empty)
        (hs.mono fun _ hj => hj.moving_frame)
      refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
      filter_upwards [h₁,h₂] with j hj hj'
      constructor
      · have hh : marked Unit (Z j) (word (θ j) (μ j) (rest a (B j))) = X j := by
          funext σ
          simp [marked,X]
        rw [hh] at hj
        exact hj.trans (le_max_left _ _)
      · have hh : marked Empty (Z j) (word (θ j) (μ j) (one a (B j))) = Y j := by
          funext σ
          simp [marked,word,one,Y]
        rw [hh] at hj'
        exact hj'.trans (le_max_right _ _)
    · intro t ht'
      refine (he t ht').congr fun j => ?_
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      change Z j σ * word (θ j) (μ j) (slide (B j) a k (t j)) σ =
        (Z j σ * word (θ j) (μ j) (rest a (B j)) σ) * value (θ j) (μ j) (B j a) (moveSpin _ σ)
      rw [slide_product (hν j),mul_assoc]
  refine hret.congr fun j => ?_
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change (Z j σ * word (θ j) (μ j) (rest a (B j)) σ) * value (θ j) (μ j) (B j a) σ =
    Z j σ * word (θ j) (μ j) (B j) σ
  rw [erase_product (μ j) a (B j),mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group
end
