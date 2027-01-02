module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A signed pair of actual preparations pays for a small
conditional information. The first term is the projected cost,
the second is removable by density at each fixed mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever

open Set Metric Filter
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Filtered (real)
open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Cap.Signal (total)
open Section (charge)
open Refined.Dyadic (step)
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω y : H} {K : Submodule ℂ H} {U : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {M : Set ℂ → VonNeumannAlgebra H}
    {p : ℂ} {q s l A R κ b t : ℝ} {x z : Bool → H} {c : Bool → ℝ}
    {N S T E : Set ℂ} {n : ℕ}
    [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]

local notation "J" => modularConjugation (standard u v)
local notation "C" => Scalar.center Ω U

def rate (A q l s : ℝ) := 2 * coefficient A s * ((100/l)*s)^q

theorem bound (f : Charts M Ω U K q) (hb : conjugate U B = B) (hk : Nest.Reduces u v K)
    (hl : 0 < l) (hi : M (ball p l) ≤ B)
    (hA : 0 ≤ A) (h : Dyadic.Small n s R N S T) (hs : 0 < s) (hs' : 100*s ≤ l)
    (hp : ∀ w ∈ N ∪ S ∪ T, dist w p ≤ 40*s)
    (g : Blend.Growth (M (ball p (100*s))) Ω (M N) (M T) (M S) (Piece.amount A s) 30)
    (hy : y ∈ K) (c : Bool → ℝ) (hz : ∀ i, Quarter.Pairs u v (x i) (z i) 1)
    (hx : ∀ i, ‖x i‖ = 1) :
    |∑ i, c i * charge M (x i) Ω N S T| ≤ rate A q l s * ‖y‖ +
      2 * coefficient A s * ‖Signal.total c z - real J y‖ := by
  have hn := (f.seamless.planar.isotone (ball_subset_ball hs')).trans hi
  obtain ⟨_,_,_,_,_,_,_,⟨b⟩⟩ := f.all p (100*s) (by positivity)
  let r := b.base.cyclic
  let t := b.base.dual
  let L := Nest.restrict hn r t u v
  have hL := gain f u v hb hk hl hi hs hs' hn r t hy (Signal.total c z)
  have h₁ := Piece.relation f.seamless h hp hs f.vacuum f.vacuum
  obtain ⟨w,hw,hw'⟩ := Match.conditional r t f.vacuum g
    (by unfold Piece.amount; positivity) h₁.1 h₁.2.1
  have ha (i : Bool) := (Piece.relation f.seamless h hp hs (hx i) f.vacuum).2.2
  have hg (i : Bool) : Blend.fee (M N) (M T) (M S) Ω (U (x i)) =
      Blend.fee (M N) (M T) (M S) Ω (x i) := by
    have h₂ := (Piece.relation f.seamless h hp hs ((U.norm_map _).trans (hx i)) f.vacuum).2.2
    have hf : Decay.Flip M Ω (x i) (U (x i)) := ⟨U,f.fixed,rfl,f.motion⟩
    rw [hf.charge (hx i),ha] at h₂
    exact (sub_left_inj.mp h₂).symm
  have hz' (i : Bool) : Quarter.Pairs r t (x i) (L (z i)) 1 := (Nest.read hn r t u v _).pairs (hz i)
  simp only [ha]
  rw [Signal.centered c hz' hx f.vacuum f.fixed (f.motion _) hw' hg,Signal.maps,
    ← Nest.center hn r t u v hb (f.motion _) f.fixed]
  have hw₀ : ‖w‖ ≤ coefficient A s := hw
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    ((mul_le_mul hw₀ hL (norm_nonneg _) (Pass.positive hA _)).trans_eq ?_))
  unfold rate
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever
end
