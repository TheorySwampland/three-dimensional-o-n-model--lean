module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Perturb
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Count

/-! Control the posterior change at a visit with both original
white tables, omitting only the prescribed strips next to the two
walls. The bound is uniform over their heights and supports. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset Scale StatisticalMechanics
open NonGaussian (betaChi)
open LayerBridge.Surface (InRegion)
open Bridge (Limited tags tags_limited)
open Trial.Magnetic.Joint (Copies)
open Trial.Magnetic.Joint.Copy (b b_mem make)
open Trial.Substitute (Threshold remain)

variable {ν μ : State} {R : ℕ} {N X Z E F γ K U P₀ : ℝ} {t : Grid ν R N}
    {o : Site} {S J V P : Finset Site} {Y₀ Y : Panel} {g : Gap o R S}

theorem stability (a : Bridge.Calibration ν E F γ) (hK : 0 < K) (hk : Square ν K)
    (p : t.Prepared U P₀) (q : t.Visit (t.U g J)) (hμ : InRegion betaChi V μ)
    (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hx : 0 < X) (hl : Limited (tags Y₀ ∪ tags Y) Z)
    (hp : Z/X ≤ U * whitePrice ν t.α R t.r)
    (hth : Threshold t.α (step t.J) (cost E t.C K) N) :
    q.Stability μ X V (remain Y₀ Y q.cut) := by
  let D := inside q (remain Y₀ Y q.cut)
  let c := make X D (insert q.trial q.interior) 1
  have hc : Disjoint (insert q.trial q.interior) c.labels :=
    Trial.Magnetic.Joint.Copy.disjoint ..
  have hs : ∀ d, b c d ≠ q.trial := fun d he =>
    disjoint_left.mp hc (mem_insert_self ..) (he ▸ b_mem c d)
  have he := estimates a hK hk p q hp (table q hx (retained q hl) c) hs
  have hj : J ∪ q.L ∪ q.Z ⊆ V := by
    refine Subset.trans ?_ (subset_union_left.trans hv)
    exact union_subset (union_subset subset_union_left ((q.inside_L hw).trans
      subset_union_right)) ((q.inside_Z hw).trans subset_union_right)
  exact ⟨_,Trial.Substitute.row hth he a.free hμ hj (q.clear_Z hw) (q.domain hw hv)
    (q.enclosed J) q.bounded (pinned q c a) (parent q c a) hc (fresh q)
    (fun j _ => selected_nonneg a _ _ _ j) (count q p (Geometry.core_cover g J t.w))
    (separated q _)⟩

theorem fit (a : Bridge.Calibration ν E F γ) (hK : 0 < K) (hk : Square ν K)
    (p : t.Prepared U P₀) (q : t.Visit (t.U g J)) (hμ : InRegion betaChi V μ)
    (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hx : 0 < X) (hZ : 0 ≤ Z) (hp : 2*Z/X ≤ U * whitePrice ν t.α R t.r)
    (h₀ : Y₀.Fits V Z) (hY : Y.Fits (t.W g J) Z)
    (hth : Threshold t.α (step t.J) (cost E t.C K) N) :
    q.Stability μ X V (remain Y₀ Y q.cut) := by
  rw [two_mul] at hp
  exact stability a hK hk p q hμ hw hv hx
    ((tags_limited hZ h₀).union (tags_limited hZ hY)) hp hth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
