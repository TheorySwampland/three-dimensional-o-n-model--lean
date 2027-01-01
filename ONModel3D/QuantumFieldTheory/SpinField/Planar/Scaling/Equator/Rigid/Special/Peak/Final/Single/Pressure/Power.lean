module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Pressure.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second moments pay one polarized exponential test. Fourth moments of single points pay the squared product without any disjointness hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}



namespace Pressure

structure Power (F : Frame) (B : ℝ) (I : Finset Site) (X : Observable) (n : ℕ)
    (M : ℝ) : Prop where
  bounded : IsBoundedObservable X
  support : DependsOn X (I : Set Site)
  bound : ∀ {f : Point 2 → ℝ}, PositiveSource f B → ∀ D, I ⊆ D →
    Price.mean D (F.site f) (fun σ => |X σ|^n) ≤ M

namespace Power

variable {n : ℕ} {J : Finset Site}

theorem mono (h : Power F B I X n M) (hl : M ≤ L) : Power F B I X n L :=
  ⟨h.bounded,h.support,fun hf D hd => (h.bound hf D hd).trans hl⟩

theorem one (F : Frame) (B : ℝ) (n : ℕ) : Power F B ∅ 1 n 1 := by
  refine ⟨.of_continuous continuous_const,fun _ _ _ => rfl,fun hf D _ => ?_⟩
  change Price.mean D _ (fun _ => |(1:ℝ)|^n) ≤ 1
  simp only [abs_one,one_pow,Price.mean_eq,one_mul,Price.mass]
  exact div_self_le_one _

theorem bounded_pow (h : IsBoundedObservable X) (n : ℕ) :
    IsBoundedObservable (fun σ => |X σ|^n) := by
  obtain ⟨M,hm⟩ := h.2
  exact ⟨h.1.abs.pow_const n,M^n,fun σ => by
    rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hm σ) n⟩

theorem product (hx : Power F B I X 4 M) (hy : Power F B J Y 4 L) :
    Power F B (I ∪ J) (X*Y) 2 (M+L) := by
  refine ⟨hx.bounded.mul hy.bounded,fun _ _ e => congrArg₂ (· * ·)
    ((hx.support.mono (Finset.coe_subset.mpr Finset.subset_union_left)) e)
    ((hy.support.mono (Finset.coe_subset.mpr Finset.subset_union_right)) e),?_⟩
  intro f hf D hd
  have ha := bounded_pow hx.bounded 4
  have hb := bounded_pow hy.bounded 4
  refine (Price.mean_mono D _ (bounded_pow (hx.bounded.mul hy.bounded) 2)
    (ha.add hb) ?_).trans ?_
  · intro σ
    change |X σ * Y σ|^2 ≤ |X σ|^4 + |Y σ|^4
    rw [abs_mul]
    nlinarith only [sq_nonneg (|X σ|^2-|Y σ|^2),sq_nonneg (|X σ| * |Y σ|)]
  rw [Price.mean_add _ _ ha hb]
  exact add_le_add (hx.bound hf _ (Finset.subset_union_left.trans hd))
    (hy.bound hf _ (Finset.subset_union_right.trans hd))

end Power

def mark (X V : Observable) (t : ℝ) (h : ℝ → ℝ) : Observable :=
  fun σ => X σ * (exp (t*V σ)*h (V σ))

theorem mark_bounded {h : ℝ → ℝ} (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hh : Continuous h) (hb : ∀ s, |h s| ≤ 1) (t : ℝ) : IsBoundedObservable (mark X Y t h) :=
  hx.mul ((Price.exp_bounded (hy.smul t)).mul
    ⟨hh.measurable.comp hy.1,1,fun _ => hb _⟩)

theorem mark_bound {h : ℝ → ℝ} (ht : |t| ≤ 1) (hb : ∀ s, |h s| ≤ 1)
    (x y : ℝ) : |x*(exp (t*y)*h y)| ≤ |x|^2 + exp (2/1*|y|) := by
  have he : t*y ≤ |y| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht)
  rw [abs_mul,abs_mul,abs_exp,div_one,two_mul,exp_add]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (exp_pos _).le (hb _)).trans (exp_le_exp.mpr he))
      (abs_nonneg _)).trans ?_
  nlinarith only [sq_nonneg (|x| - exp |y|),mul_nonneg (abs_nonneg x) (exp_pos |y|).le]

theorem mark_mean {h : ℝ → ℝ} (hc : Ratio F B C)
    (hf : PositiveSource f B) (hg : Small g) (hx : Power F B I X 2 M)
    (ht : |t| ≤ 1) (hh : Continuous h) (hb : ∀ s, |h s| ≤ 1)
    {D : Finset Site} (hd : I ⊆ D) (hi : F.CoversField g D) :
    Price.mean D (F.site f) (fun σ => |mark X (F.field g) t h σ|) ≤ M+C := by
  have he := hc hf hg hi
  have hy := Power.bounded_pow hx.bounded 2
  have hw := Price.envelope_bounded he.bounded 1
  refine (Price.mean_mono D _ (mark_bounded hx.bounded he.bounded hh hb t).abs
    (hy.add hw) (fun σ => mark_bound ht hb _ _)).trans ?_
  rw [Price.mean_add _ _ hy hw]
  exact add_le_add (hx.bound hf D hd) he.bound

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
