module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Vector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common bound for an entire combination on a small window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores joined combined joined_fine)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open scoped Topology InnerProductSpace

variable {β ι κ : Type} [Fintype β] [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {E T V : Set ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x z : β → H} {c : β → ℝ}
    {y Ω : H} {s a b r u C : ℝ} {B : VonNeumannAlgebra H} {U : Motion H}
    {f : β → Finset (Finset ι) → ℝ} {g : β → Finset (Finset κ) → ℝ}

open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Section (charge)
open Refined.Dyadic (step)
variable {K : Submodule ℂ H} {q l A R t : ℝ} {N S : Set ℂ} {p : ℂ} {n : ℕ}
    {w : H}

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]

theorem bound (f : Charts M Ω U K q)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hb : conjugate U B = B) (hk : Nest.Reduces u v K)
    (hl : 0 < l) (hi : M (ball p l) ≤ B)
    (hA : 0 ≤ A) (h : Dyadic.Small n s R N S T) (hs : 0 < s) (hs' : 100*s ≤ l)
    (hp : ∀ y ∈ N ∪ S ∪ T, dist y p ≤ 40*s)
    (g : Blend.Growth (M (ball p (100*s))) Ω (M N) (M T) (M S) (Piece.amount A s) 30)
    (c : β → ℝ) (hy : ∀ i, Quarter.Pairs u v (x i) (z i) 1) (hx : ∀ i, ‖x i‖ = 1)
    (hz : ∀ i, z i ∈ K) :
    |∑ i, c i * charge M (x i) Ω N S T| ≤ coefficient A s *
      (‖Scalar.center Ω U (total c z)‖ * ((100/l)*s)^q) := by
  have ht : 100/l*s ∈ Ioc (0:ℝ) 1 := by
    rw [div_mul_eq_mul_div]
    exact ⟨by positivity,(div_le_one hl).mpr hs'⟩
  have he : 100/l*s*l = 100*s := by rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hl.ne']
  have hn := (f.seamless.planar.isotone (ball_subset_ball hs')).trans hi
  obtain ⟨_,_,_,_,_,_,_,⟨b⟩⟩ := f.all p (100*s) (by positivity)
  let r := b.base.cyclic
  let t := b.base.dual
  let L := Nest.restrict hn r t u v
  have hh : ∀ (D : VonNeumannAlgebra H), D = M (ball p (100/l*s*l)) →
      ∀ (hj : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω),
        ‖Nest.restrict hj r t u v (Scalar.center Ω U (total c z))‖ ≤
          ‖Scalar.center Ω U (total c z)‖ * (100/l*s)^q := by
    rintro _ rfl hj r t
    exact Nest.local_gain f hk hl ht hi hj r t hb (mem c hz)
  have hL := hh _ (by rw [he]) hn r t
  have h₁ := Piece.relation f.seamless h hp hs f.vacuum f.vacuum
  obtain ⟨w,hw,hw'⟩ := Match.conditional r t f.vacuum g
    (by unfold Piece.amount; positivity) h₁.1 h₁.2.1
  have ha (i : β) := (Piece.relation f.seamless h hp hs (hx i) f.vacuum).2.2
  have hflip (i : β) : Decay.Flip M Ω (x i) (U (x i)) := ⟨U,f.fixed,rfl,f.motion⟩
  have hg (i : β) : Blend.fee (M N) (M T) (M S) Ω (U (x i)) =
      Blend.fee (M N) (M T) (M S) Ω (x i) := by
    have h₂ := (Piece.relation f.seamless h hp hs ((U.norm_map _).trans (hx i)) f.vacuum).2.2
    rw [(hflip i).charge (hx i),ha] at h₂
    exact (sub_left_inj.mp h₂).symm
  have hz' (i : β) : Quarter.Pairs r t (x i) (L (z i)) 1 := (Nest.read hn r t u v _).pairs (hy i)
  simp only [ha]
  rw [centered c hz' hx f.vacuum f.fixed (f.motion _) hw' hg,maps,← Nest.center hn r t u v hb (f.motion _) f.fixed]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul hw hL (norm_nonneg _) (Pass.positive hA _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
