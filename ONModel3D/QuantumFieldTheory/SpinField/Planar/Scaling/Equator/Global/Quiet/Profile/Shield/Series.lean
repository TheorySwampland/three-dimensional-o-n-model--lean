module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Stack

/-! Apply the covariance chain on a single finite lattice. Both reference
moments use the induced graph at the corresponding end of the series. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Pressure
open Sphere.Barrier.Shell (inside beyond beyond_anti)

variable {Ω D : Finset Site} {a : Site → ℝ} {R n : ℕ} {k : ℝ} {F G : Reading ↥Ω}

theorem Stack.chain (h : Stack Ω a k R n) (o : ↥Ω) (hR : 8 ≤ R) (ha : 0 ≤ a) (hk : 1 < k)
    (hD : D ⊆ Ω) (hu : Ω \ box (R/8) ⊆ D) :
    Chain k (graph o (Ω \ box (8*radius R n)) a) (beyond Ω (512*radius R n-1))
      n (graph o D a) (graph o (D ∩ box (8*R)) a) (inside Ω R) := by
  induction n generalizing R D with
  | zero =>
    rw [show radius R 0 = R by simp [radius]]
    exact .last (annular_gate o hR ha hk h.inner h.outer hD hu).pairing (Finset.Subset.refl _)
  | succ n ih =>
    have ht := annular_gate o hR ha hk h.inner h.outer hD hu
    rw [radius_succ]
    refine .next ht (beyond_anti ?_) (ih h.tail (by omega) Finset.sdiff_subset ?_)
    · have := radius_ge (1024*R) n
      omega
    · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega))

theorem Stack.bound (h : Stack Ω a k R (n+1)) (o : ↥Ω) (hR : 8 ≤ R)
    (ha : 0 ≤ a) (hk : 1 < k) (hF : Continuous F) (hf : Supported (inside Ω R) F)
    (hG : Continuous G) (hg : Supported (beyond Ω (512*radius R (n+1)-1)) G) :
    covariance (graph o Ω a) F G ^ 2 ≤ totalCost k * factor k ^ n *
      moment (graph o (Ω ∩ box (8*R)) a) F ^ 2 *
      moment (graph o (Ω \ box (8*radius R (n+1))) a) G ^ 2 :=
  (h.chain o hR ha hk (Finset.Subset.refl _) Finset.sdiff_subset).bound hk hF hf hG hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
