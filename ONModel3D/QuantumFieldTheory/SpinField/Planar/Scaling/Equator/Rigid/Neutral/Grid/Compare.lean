module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Primary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! One-sided comparisons of unscaled spin words on a single integer
grid. On a sequence realizing a cluster, each tuple may use its
own arbitrarily late indices. The indices do not have to agree
between two tuples or between two orders. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Config)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {m R : ℕ} {x : Config 2 (m+m)} {X Y : Fin (m+m) → Site}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))

include hν hS hp ha hl

theorem Lift.compare (hR : 0 < R) (hx : Lift R x X) (hy : Lift R (positions x) Y)
    (hi : Function.Injective x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop,
      raw ν Y (scale R (a j)) ≤ (1+ε) * raw ν X (scale R (a j))) :
    entry Q (positions x) ≤ entry Q x := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp (show Q ∈ clusterLaws ν S p from ⟨a,ha,hl⟩)
  have h₁ := hx.read hν hS hp ha hl hu hR hi
  have h₂ := hy.read hν hS hp ha hl hu hR (Reflect.injective hi)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (ht.const_add 1).mul_const (entry Q x)
  rw [add_zero,one_mul] at he
  refine le_of_tendsto_of_tendsto tendsto_const_nhds he ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine le_of_tendsto_of_tendsto_of_frequently h₂ (h₁.const_mul (1+ε)) ?_
  refine (h ε hε).mono fun j hj => ?_
  rw [mul_left_comm (1+ε)]
  exact mul_le_mul_of_nonneg_left hj (pow_pos (axialUnit hν (a j)).property _).le

theorem primary
    (h : ∃ᶠ m : ℕ in atTop, ∀ R : ℕ, 0 < R → ∀ X Y : Fin (m+m) → Site,
      Matching R X Y → ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop,
        raw ν Y (scale R (a j)) ≤ (1+ε) * raw ν X (scale R (a j))) :
    ∃ Δ, Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  refine primary_of_mirrors hν hS hp hQ ?_
  refine (h.and_eventually (eventually_gt_atTop 0)).mono fun m hm =>
    surface_of_exact hν hS hp hQ hm.2 ?_
  intro x hx
  obtain ⟨R,hR,X,Y,_,_,hX,hY,_⟩ := common hx hx
  exact Lift.compare hν hS hp ha hl hR hX hY hx.1.1 (hm.1 R hR X Y (hX.matching hY hR hx.1))

omit ha hl in
theorem measured
    (h : ∃ᶠ m : ℕ in atTop, ∀ R : ℕ, 0 < R → ∀ X Y : Fin (m+m) → Site,
      Matching R X Y → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, raw ν Y k ≤ (1+ε) * raw ν X k) :
    Measured ν S p := by
  refine (measured_iff hν hS hp).mpr ?_
  rintro Q ⟨a,ha,hl⟩
  apply primary hν hS hp ha hl
  exact h.mono fun _ hm R hR X Y hxy ε hε =>
    ((scale_limit hR ha).eventually (hm R hR X Y hxy ε hε)).frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
