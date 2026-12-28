module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Path
import Mathlib.Tactic.Ring

/-!
# A punctured Liouville theorem in three dimensions

Reflection gives equality at two points differing in one coordinate.
Replacing all three coordinates by a common fresh number joins any
two regular points without crossing the exceptional set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}
variable {S : Finset Space}

theorem Regular.neg (h : Regular S f) : Regular S (fun t => -f t) := by
  refine ⟨fun z hz => (h.cont z hz).neg,fun z hz => ?_,fun z => ?_⟩
  · simpa only [zero_sub,sub_zero] using (TraceAt.const z 0).sub (h.trace z hz)
  · simpa only [zero_sub] using (SmallAt.of_continuous
      (show ContinuousAt (fun _ : Space => (0 : ℝ)) z from continuousAt_const)).sub (h.small z)

theorem Exterior.neg (h : Exterior f) : Exterior (fun t => -f t) := by
  obtain ⟨C,R,hr⟩ := h
  exact ⟨C,R,fun t ht => by rw [abs_neg]; exact hr t ht⟩

theorem Regular.reflect_le (h : Regular S f) (hb : Exterior f)
    (hx : x ∉ S) (hx' : reflect i y x ∉ S) (hi : y i ≤ x i) :
    f x ≤ f (reflect i y x) := by
  classical
  have hS : x ∉ S ∪ S.image (reflect i y) := by
    rw [Finset.mem_union,Finset.mem_image]
    rintro (hm|⟨z,hz,rfl⟩)
    · exact hx hm
    exact hx' (by rwa [reflect_twice])
  apply sub_nonpos.mp
  refine (h.difference i y).compare hS hi (fun z _ he => by rw [reflect_fixed he,sub_self]) ?_
  obtain ⟨C,hC,hb'⟩ := hb.from_center y
  refine ⟨C+C,add_pos hC hC,?_⟩
  filter_upwards [hb'] with R hR z hz
  have hu : dist (reflect i y z) y = R := by
    simpa only [reflect_fixed (show y i = y i from rfl)] using (reflect_dist i y z y).trans hz
  rw [sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans (hR z hz)) ((neg_le_abs _).trans (hR _ hu))

theorem Regular.liouville (h : Regular S f) (hb : Exterior f) (hx : x ∉ S) (hy : y ∉ S) :
    f x = f y := by
  refine path_equal ?_ hx hy
  intro j z u hu hv hi
  exact le_antisymm (h.reflect_le hb hu hv hi) (neg_le_neg_iff.mp
    (h.neg.reflect_le hb.neg hu hv hi))

theorem Regular.limit_value (h : Regular S f) (hb : Exterior f) (hx : x ∉ S)
    {u : ℕ → Space} (hu : Tendsto (fun n => ‖u n‖) atTop atTop)
    (ha : Tendsto (fun n => f (u n)) atTop (𝓝 a)) : f x = a := by
  have hn : ∀ᶠ n in atTop, u n ∉ S := by
    have hgt : ∀ᶠ n in atTop, ∀ y ∈ S, ‖y‖ < ‖u n‖ :=
      (eventually_all_finset S).mpr fun y _ => hu.eventually (eventually_gt_atTop ‖y‖)
    filter_upwards [hgt] with n hn
    exact fun hm => (lt_irrefl _) (hn (u n) hm)
  have he : (fun _ : ℕ => f x) =ᶠ[atTop] fun n => f (u n) :=
    hn.mono fun _ hn' => h.liouville hb hx hn'
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he) ha


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
