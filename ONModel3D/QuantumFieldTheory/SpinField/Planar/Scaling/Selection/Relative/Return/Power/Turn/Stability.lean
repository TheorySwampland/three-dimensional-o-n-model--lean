module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Stability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual posterior stability at a marked visit with a prescribed
bad-set exponent. Only the moment order and threshold change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power

open Filter Finset StatisticalMechanics UniqueCFT.Entropy NonGaussian
open Equator.Window Equator.Window.Ramp
open Budget.Plan (Grid)
open Budget.Plan.Scale (sigma margin)
open Budget.Plan.Row
open Budget.Trial
open Budget.Trial.Substitute (Order decay rowConstant rowConstant_one Perturbation)
open Budget.Trial.Magnetic (Tag)
open Budget.Trial.Magnetic.Joint
open LayerBridge.Surface (InRegion)

def StabilityThreshold (k : ℕ) (α h H N : ℝ) : Prop :=
  ∃ r q : ℕ, Order α h H N r q ∧
    Shell.Allowance.Bound (margin α / 4096) (margin α / 512)
      4 (decay α h) N (rowConstant H r) r q (k+1)

theorem eventually_stability_threshold {α h : ℝ} (ha : 0 < α) (hh : 0 < h)
    (H : ℝ) {k : ℕ} (hk : 49 ≤ k) :
    ∀ᶠ N : ℝ in atTop, StabilityThreshold k α h H N := by
  have hm := Budget.Plan.Scale.margin_pos ha
  have hs : 0 < sigma α h := by
    unfold sigma Budget.Plan.Scale.zeta Budget.Plan.Scale.epsilon
    positivity
  obtain ⟨r, hr⟩ := Shell.Allowance.select
    (by linarith only [hm] : 2 * (margin α / 4096) < margin α / 512)
    (show 0 < decay α h from lt_min (by positivity) (by positivity)) 4 (k+1)
  filter_upwards [eventually_ge_atTop 6,
    hr (rowConstant H r) (zero_le_one.trans (rowConstant_one H r))] with N hn h
  obtain ⟨q,c⟩ := h
  refine ⟨r,q,⟨hn,⟨c.even,c.degree,c.diagonal,c.off,c.tail,?_⟩⟩,c⟩
  intro L hL v b hv hv' hb hb'
  refine (c.price L hL hv hv' hb hb').trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact pow_le_pow_right₀ (by linarith only [hn]) (by omega)

private theorem row_charge {α h H N : ℝ} {r q k : ℕ} (t : Order α h H N r q)
    (b : Shell.Allowance.Bound (margin α / 4096) (margin α / 512)
      4 (decay α h) N (rowConstant H r) r q (k+1))
    {L : Finset Tag} (hc : (L.card : ℝ) ≤ N^4) :
    6 * allowance (N^(-(margin α / 4096))) (rowConstant H r * N^(-(margin α / 512)))
      r L q ≤ 1/N^k := by
  have hn := t.pos
  have hrow : 0 ≤ rowConstant H r := zero_le_one.trans (rowConstant_one H r)
  have hv : 1 / N^(-(margin α / 4096)) ≤ rowConstant H r * N^(margin α / 4096) := by
    rw [Real.rpow_neg t.pos.le,div_inv_eq_mul,one_mul]
    exact le_mul_of_one_le_left (Real.rpow_nonneg t.pos.le _) (rowConstant_one H r)
  have hx : (L.card:ℝ) ≤ N^(4:ℝ) := by simpa using hc
  have hp := b.price L hx (by positivity) hv (by positivity)
    (le_refl (rowConstant H r * N^(-(margin α / 512))))
  refine (mul_le_mul t.large hp (allowance_nonneg (by positivity) (by positivity) _ _ _) t.pos.le).trans_eq ?_
  rw [pow_succ]
  field_simp

section

variable {ν : Channel.State} {X N α h H u : ℝ} {q r : ℕ} {A : Finset Tag}
    {D : Finset White.Tag} {j : Tag} {m : Tag → ℝ} {c : Copies X D 1}

open StatisticalMechanics
open NonGaussian (betaChi)

variable {η : Channel.State} {U L Z T Q : Finset Site}
    {D' : Finset White.Tag} {A' : Finset Tag}

/-- The perturbation hypothesis at a single visit follows from the
nine lattice row estimates. Only the reports inside T are tested.
All Gaussian and magnetic reports appear in the resulting posterior. -/
theorem powered_row {k : ℕ} (t : StabilityThreshold k α h H N) (z : Estimates ν A j D (Copy.b c) m N α h H)
    (hν : IsFreeBoundaryState betaChi ν) (hη : InRegion betaChi U η)
    (hL : L ∪ Z ⊆ U) (hZ : Disjoint Z L) (ht : T ⊆ U \ (L ∪ Z))
    (hn : neighborhood T \ T ⊆ L ∪ Z) (hq : Q ⊆ T)
    (hw : Lattice ν (T \ Q) (A ∪ c.labels) m (B ν))
    (hs : Lattice ν T (insert j A ∪ c.labels) m (B ν))
    (hc : Disjoint (insert j A) c.labels) (hj : j ∉ A)
    (hm : ∀ i ∈ insert j A, 0 ≤ m i) (hcard : ((insert j A).card:ℝ) ≤ N^4)
    (hsep : Magnetic.Joint.Separated T D D' A A') :
    Perturbation η X U L Z Q D' A' j (N^(-(margin α / 4096))) (1/N^k)
      (bad η X U (L ∪ Z) D A j Q (N^(-(margin α / 4096)))) := by
  obtain ⟨r,q,t,b⟩ := t
  have hu := hs.inside j (mem_union_left _ (mem_insert_self ..))
  refine Perturbation.localize hsep hη hL hZ ht hn hq hu ?_
  have hv : 0 < N^(-(margin α / 4096)) := Real.rpow_pos_of_pos t.pos _
  have hv' : N^(-(margin α / 4096)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos t.one (by unfold margin; exact neg_nonpos.mpr (by positivity))
  exact (Budget.Trial.Magnetic.Joint.pinned hν hη hL ht hn hq hw hs
    (Budget.Plan.Row.symm ν) hc hj (Subset.refl _)
    (t.control z hν hj hm hcard) hv hv').trans (row_charge t b hcard)

end

section

open Finset Budget.Plan.Scale StatisticalMechanics
open NonGaussian (betaChi)
open Bridge (Limited tags tags_limited)
open Budget.Trial.Magnetic.Joint (Copies)
open Budget.Trial.Magnetic.Joint.Copy (b b_mem make)
open Budget.Trial.Substitute (Threshold remain)

variable {ν μ : State} {R : ℕ} {N X Z E F γ K U P₀ : ℝ} {t : Grid ν R N}
    {o : Site} {S J V P : Finset Site} {Y₀ Y : Panel} {g : Gap o R S}

theorem stability {k : ℕ} (a : Bridge.Calibration ν E F γ) (hK : 0 < K) (hk : Square ν K)
    (p : t.Prepared U P₀) (q : t.Visit (t.U g J)) (hμ : InRegion betaChi V μ)
    (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hx : 0 < X) (hl : Limited (tags Y₀ ∪ tags Y) Z)
    (hp : Z/X ≤ U * whitePrice ν t.α R t.r)
    (hth : StabilityThreshold k t.α (step t.J) (cost E t.C K) N) :
    ∃ A, Perturbation μ X V (J ∪ q.L) q.Z q.Q (remain Y₀ Y q.cut) q.A q.trial
      (N^(-(margin t.α/4096))) (1/N^k) A := by
  let D := inside q (remain Y₀ Y q.cut)
  let c := make X D (insert q.trial q.interior) 1
  have hc : Disjoint (insert q.trial q.interior) c.labels :=
    Budget.Trial.Magnetic.Joint.Copy.disjoint ..
  have hs : ∀ d, b c d ≠ q.trial := fun d he =>
    disjoint_left.mp hc (mem_insert_self ..) (he ▸ b_mem c d)
  have he := estimates a hK hk p q hp (table q hx (retained q hl) c) hs
  have hj : J ∪ q.L ∪ q.Z ⊆ V := by
    refine Subset.trans ?_ (subset_union_left.trans hv)
    exact union_subset (union_subset subset_union_left ((q.inside_L hw).trans
      subset_union_right)) ((q.inside_Z hw).trans subset_union_right)
  exact ⟨_,powered_row hth he a.free hμ hj (q.clear_Z hw) (q.domain hw hv)
    (q.enclosed J) q.bounded (pinned q c a) (parent q c a) hc (fresh q)
    (fun j _ => selected_nonneg a _ _ _ j) (count q p (Budget.Geometry.core_cover g J t.w))
    (separated q _)⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power
end
