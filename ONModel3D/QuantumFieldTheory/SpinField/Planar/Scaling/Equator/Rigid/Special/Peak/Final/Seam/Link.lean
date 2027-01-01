module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Price two normalized readings and their discrepancy on the common support outside all holes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

structure Link (L ε x y : ℝ) : Prop where
  left : |x| ≤ L
  right : |y| ≤ L
  gap : |x-y| ≤ L*ε

theorem pack_both (hf : CompactSource f) (hg : CompactSource g)
    (hv : ∀ j ∈ I, Source.Expansion.Avoids F f f (b₀ j))
    (hw : ∀ j ∈ I, Source.Expansion.Avoids G g g (b₀ j))
    (hh : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (b₀ i).guard (b₀ j).guard) :
    ∃ D U, Packing D U b₀ I ∧ F.CoversField f U ∧ G.CoversField g U := by
  let W := I.biUnion fun j => (b₀ j).guard
  obtain ⟨D,hD⟩ := F.covers_compact hf.compact
  obtain ⟨Z,hZ⟩ := G.covers_compact hg.compact
  let U := (D ∪ Z) \ W
  refine ⟨U ∪ W,U,⟨Finset.subset_union_left,fun i hi z hz =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hz⟩),?_,hh⟩,?_,?_⟩
  · intro i hi
    exact Finset.disjoint_left.mpr fun _ hz hz' => (Finset.mem_sdiff.mp hz).2
      (Finset.mem_biUnion.mpr ⟨i,hi,hz'⟩)
  · intro y hy z hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hD y hy z hz),?_⟩
    intro h
    obtain ⟨j,hj,hz'⟩ := Finset.mem_biUnion.mp h
    exact hy (hv j hj z hz' y hz).1
  intro y hy z hz
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hZ y hy z hz),?_⟩
  intro h
  obtain ⟨j,hj,hz'⟩ := Finset.mem_biUnion.mp h
  exact hy (hw j hj z hz' y hz).1

theorem ratio_bound (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (ha : Price.Rate K) (hf : PositiveSource f H) (hg : PositiveSource g H) (hh : g ≤ f)
    (hd : Packing D U b₀ I) (hu : F.CoversField g U) :
    |Source.Expansion.raw F g (bundle b₀ I 1)/F.mass f| ≤ charge K b₀ I := by
  have hj := zero_lt_one.trans_le (Frame.mass_one hν hρ hf.toCompactSource hf.nonneg)
  rw [abs_div,abs_of_pos hj,div_le_iff₀ hj]
  exact (packed hν hρ hg ha hd hu).trans (mul_le_mul_of_nonneg_left
    (Frame.mass_mono hν hρ hg.toCompactSource hf.toCompactSource hg.nonneg hh)
    (ha.price_nonneg ..))

theorem Pair.link {f' g' : Point 2 → ℝ} (h : Pair F G f g i B C H K r)
    (hf : PositiveSource f' H) (hg : PositiveSource g' H) (hf' : f' ≤ f) (hg' : g' ≤ g)
    (hc : Close F.ν i B r (F.site f') (G.site g'))
    (hv : ∀ j ∈ I, Source.Expansion.Avoids F f' f' (b₀ j))
    (hw : ∀ j ∈ I, Source.Expansion.Avoids G g' g' (b₀ j))
    (hh : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (b₀ i).guard (b₀ j).guard) :
    Link (charge K b₀ I) (2*(r*(4*C))) (Source.Expansion.raw F f' (bundle b₀ I 1)/F.mass f)
      (Source.Expansion.raw G g' (bundle b₀ I 1)/G.mass g) := by
  obtain ⟨D,U,hd,h₀,h₁⟩ := pack_both hf.toCompactSource hg.toCompactSource hv hw hh
  have hν : IsFreeBoundaryState betaChi G.ν := by rw [h.equal]; exact h.law
  exact ⟨ratio_bound h.law h.left h.rate h.first hf hf' hd h₀,
    ratio_bound hν h.right h.rate h.second hg hg' hd h₁,h.result hf hg hf' hg' hc hd h₀ h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
