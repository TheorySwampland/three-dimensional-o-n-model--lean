module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Raw

/-! Factor a translated transposed kernel across a nonsymmetric
lattice cut. The center, the probe radius and the two plane distances
are arbitrary integers with strict separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter
open StatisticalMechanics hiding move
open PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Detection.Positive (Kernel square read transpose)
open Detection.Positive.Transfer (move preserving)
open Detection.Positive.Opposite (turn reverse predict_transpose)
open Detection.Positive.Cross (Space wave)
open Detection.Mixing (borel borel_wave borel_zero bounded_square)
open CenterPlane (measurable_observed)
open Stiffness.Markov (reindex reindex_symm mirror integral_mirror_mul)
open Stress.Fixed.Construction.Displacement (coord_le)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped InnerProductSpace

variable {p a r h : ℕ} {X : Observable}

theorem initial_turn (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (hp : r < p) (hh : 1 ≤ h) (J : Kernel ↥(square h)) :
    (∫ σ, X σ * read h (transpose J) (shift (center p) σ) ∂vacuum) =
      ∫ σ, X σ * reverse (read h J) (shift (center p) σ) ∂vacuum := by
  let H := X ∘ reindex (move p).symm
  have hm := move_bound hX p
  have hd : DependsOn H (square h : Set Site)ᶜ := by
    intro σ τ he
    apply hx
    intro x hx'
    refine he ((move p).symm x) ?_
    intro hz
    have h₁ := (coord_le hx' 2).2
    have h₂ : (move p).symm x 2 = 0 := (Finset.mem_filter.mp hz).2
    simp [move] at h₂
    omega
  have ht := Wall.pull (A := square h) (read h (transpose J)) hm.1 hd (hm.integrable _)
  have hu := Wall.pull (A := square h) (reverse (read h J)) hm.1 hd (hm.integrable _)
  rw [predict_transpose hh (transpose J),show transpose (transpose J) = J from rfl] at ht
  have hv := ht.trans hu.symm
  rw [← shifted_integral p (fun σ => read h (transpose J) σ * H σ),
    ← shifted_integral p (fun σ => reverse (read h J) σ * H σ)] at hv
  have he (σ) : H (shift (center p) σ) = X σ := congrArg X (reindex_symm (move p) σ)
  refine Eq.trans ?_ (hv.trans ?_)
  · exact integral_congr_ae (.of_forall fun σ => by dsimp only; rw [he,mul_comm])
  exact integral_congr_ae (.of_forall fun σ => by dsimp only; rw [he,mul_comm])

theorem cut (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (hp : r ≤ p) (ha : 1 ≤ a) (hh : 1 ≤ h) (J : Kernel ↥(square h)) :
    (∫ σ, X σ * read h (transpose J) (shift (center (p+a)) σ) ∂vacuum) =
      ⟪borel p X,wave a (read h J)⟫_ℝ := by
  have h₁ : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ)) :=
    hx.mono fun _ he => ((coord_le he 2).2).trans (Int.ofNat_le.mpr hp)
  have h₂ := Detection.Positive.Cross.below ha J
  rw [initial_turn hX hx (show r < p+a by omega) hh,
    ← split_plane hX h₁ h₂,← shifted_integral p (fun σ => X (reindex (move p).symm σ) *
      reverse (read h J) (shift (center a) σ))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : reindex (move p).symm (shift (center p) σ) = σ := reindex_symm (move p) σ
  have hg : shift (center a) (shift (center p) σ) = shift (center (p+a)) σ := by
    funext x
    refine congrArg σ ?_
    rw [← add_assoc,center,center,center,← Pi.single_add,Nat.cast_add]
  dsimp only
  rw [he,hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
