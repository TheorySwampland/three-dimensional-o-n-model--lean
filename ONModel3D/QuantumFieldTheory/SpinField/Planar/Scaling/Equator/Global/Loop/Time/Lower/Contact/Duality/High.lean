module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Dagger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Restriction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Dagger
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Compress
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Reduce
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Column
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Remove all high digits above a finite window from a fixed digit operator. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Filter MeasureTheory StatisticalMechanics Matrix UniqueCFT.Entropy
open Light
open Light.Edge
open Light.Plane (restrict atom atom_limit sampleAtom)
open Equator.Plane (Bit block mem_block)
open Equator.Plane.Bridge (Config Row)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

attribute [local irreducible] Light.Plane.restrict Light.Plane.sampleAtom

private theorem average_uniform {s : Finset Bit} {i : Bit} (hi : i ∈ s)
    (M : Matrix (Row s) (Row s) ℂ) :
    ∃ N : Matrix (Row (s.erase i)) (Row (s.erase i)) ℂ, ‖N‖ ≤ ‖M‖ ∧
      ∀ {w : Finset Bit} (hs : s ⊆ w),
        average (hs hi) * Wave.onRegion hs M * average (hs hi) =
          Wave.onRegion ((Finset.erase_subset i s).trans hs) N * average (hs hi) := by
  obtain ⟨N, hN, he⟩ := average_local hi M
  refine ⟨N, hN, fun {w} hs => ?_⟩
  let T := Matrix.toEuclideanCLM (n := Row s) (𝕜 := ℂ)
  let F := (regionHom hs).comp T.symm.toStarAlgHom
  have hF (P : Matrix (Row s) (Row s) ℂ) : F (T P) = Wave.onRegion hs P := by
    change regionHom hs (T.symm (T P)) = Wave.onRegion hs P
    rw [StarAlgEquiv.symm_apply_apply, regionHom_apply]
  have hA : F (average hi) = average (hs hi) := by
    rw [Edge.average, map_smul, map_add, map_one, ← swap_eq_matrix hi]
    change (1/2 : ℂ) • (1 + F (T (flipMatrix hi))) = average (hs hi)
    rw [hF, ← swap_eq_onRegion]
    rfl
  have hR : F (Wave.onRegion (Finset.erase_subset i s) N) =
      Wave.onRegion ((Finset.erase_subset i s).trans hs) N := by
    change regionHom hs (T.symm (Wave.onRegion (Finset.erase_subset i s) N)) = _
    rw [regionHom_apply, onRegion_trans]
  have he' := congrArg F he
  change F (average hi * T M * average hi) =
    F (Wave.onRegion (Finset.erase_subset i s) N * average hi) at he'
  simpa only [map_mul, hA, hF, hR] using he'

private theorem reduce_uniform {u s : Finset Bit} (hu : u ⊆ s)
    (M : Matrix (Row s) (Row s) ℂ) :
    ∃ N : Matrix (Row u) (Row u) ℂ, ‖N‖ ≤ ‖M‖ ∧
      ∀ {w : Finset Bit} (hs : s ⊆ w) (x y : EuclideanSpace ℂ (Row w)), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        (∀ i (hi : i ∈ s \ u), ‖average (hs (Finset.mem_sdiff.mp hi).1) x-x‖ ≤ toll i) →
        (∀ i (hi : i ∈ s \ u), ‖average (hs (Finset.mem_sdiff.mp hi).1) y-y‖ ≤ toll i) →
        ‖inner ℂ x (Wave.onRegion hs M y) - inner ℂ x (Wave.onRegion (hu.trans hs) N y)‖ ≤
          4*‖M‖*∑ i ∈ s \ u, toll i := by
  revert hu M
  refine Finset.strongInductionOn s ?_
  intro s ih hu M
  by_cases he : s ⊆ u
  · have hEq : s = u := Finset.Subset.antisymm he hu
    subst s
    exact ⟨M, le_rfl, by simp⟩
  obtain ⟨i, hi, hiu⟩ := Finset.not_subset.mp he
  have hi' : i ∈ s \ u := Finset.mem_sdiff.mpr ⟨hi, hiu⟩
  have hue : u ⊆ s.erase i := fun j hj => Finset.mem_erase.mpr ⟨fun h => hiu (h ▸ hj), hu hj⟩
  obtain ⟨M', hM', hstep⟩ := average_uniform hi M
  obtain ⟨N, hN, hind⟩ := ih (s.erase i) (Finset.erase_ssubset hi) hue M'
  refine ⟨N, hN.trans hM', fun {w} hs x y hx hy hdx hdy => ?_⟩
  let he := (Finset.erase_subset i s).trans hs
  have hsub : s.erase i \ u ⊆ s \ u := by
    intro j hj
    obtain ⟨hjt, hju⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.erase_subset _ _ hjt, hju⟩
  have hrest := hind he x y hx hy (fun j hj => hdx j (hsub hj)) (fun j hj => hdy j (hsub hj))
  have hlocal := one_error hs hi M M' hM' (hstep hs) x y hx hy
    (by simpa only [mul_one] using hdx i hi') (by simpa only [mul_one] using hdy i hi')
  have hsum : (∑ j ∈ s \ u, toll j) = toll i + ∑ j ∈ s.erase i \ u, toll j := by
    rw [Finset.erase_sdiff_comm, Finset.add_sum_erase _ _ hi']
  calc
    _ ≤ ‖inner ℂ x (Wave.onRegion hs M y) - inner ℂ x (Wave.onRegion he M' y)‖ +
        ‖inner ℂ x (Wave.onRegion he M' y) - inner ℂ x (Wave.onRegion (hue.trans he) N y)‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (inner ℂ x (Wave.onRegion hs M y)) (inner ℂ x (Wave.onRegion he M' y))
        (inner ℂ x (Wave.onRegion (hue.trans he) N y))
    _ ≤ 4*‖M‖*toll i + 4*‖M'‖*∑ j ∈ s.erase i \ u, toll j :=
      add_le_add (by simpa only [mul_one] using hlocal) hrest
    _ ≤ 4*‖M‖*toll i + 4*‖M‖*∑ j ∈ s.erase i \ u, toll j := by
      have hn : 0 ≤ ∑ j ∈ s.erase i \ u, toll j := Finset.sum_nonneg fun j _ => toll_nonneg j
      gcongr
    _ = _ := by rw [hsum]; ring

variable {ν : ProbabilityMeasure Config}

private theorem cylinder_entry_limit (hν : IsFreeBoundaryState betaChi ν)
    {s a b : Finset Bit} (M : Matrix (Row s) (Row s) ℂ) (x : Row a) (y : Row b) :
    Tendsto (fun p => inner ℂ (sampleAtom p x) (Coarse.act s M p (sampleAtom p y))) (mesh atTop)
      (𝓝 (inner ℂ (atom ν x) (digit hν s M (atom ν y)))) := by
  refine move_column (E := Wave.Layer) (Coarse.act s M)
    (fun p => restrict ν p (atom ν x)) (fun p => restrict ν p (atom ν y))
    (fun p => sampleAtom p x) (fun p => sampleAtom p y) (Coarse.act_bound M)
    (fun p => Coarse.restrict_le p (atom ν y)) ?_ (atom_limit hν atTop x) (atom_limit hν atTop y) ?_
  · exact (Coarse.eventually_total hν atTop a).mono fun p hp => norm_sampleAtom_le p hp x
  · exact digit_matrix_limit hν s M (digit hν s M) (digit_strong hν s M atTop) (atom ν x) (atom ν y)

theorem high (hν : IsFreeBoundaryState betaChi ν) {B : Finset Sweep.Site} {d : ℕ} {s : Finset Bit}
    (hs : Disjoint s (block d B)) (M : Matrix (Row s) (Row s) ℂ) :
    ∃ (u : Finset Bit) (N : Matrix (Row u) (Row u) ℂ), (∀ i ∈ u, i.1 ∉ B) ∧ ‖N‖ ≤ ‖M‖ ∧
      ∀ {a b : Finset Bit} (x : Row a) (y : Row b), (∀ i ∈ a, i.2 < d) → (∀ i ∈ b, i.2 < d) →
        ‖inner ℂ (atom ν x) (digit hν s M (atom ν y)) -
          inner ℂ (atom ν x) (digit hν u N (atom ν y))‖ ≤ 4*‖M‖*budget B d := by
  classical
  let u := s.filter (fun i => i.1 ∉ B)
  have hu : u ⊆ s := Finset.filter_subset _ _
  obtain ⟨N, hN, hr⟩ := reduce_uniform hu M
  refine ⟨u, N, fun i hi => (Finset.mem_filter.mp hi).2, hN, ?_⟩
  intro a b x y ha hb
  apply le_of_tendsto ((cylinder_entry_limit hν M x y).sub (cylinder_entry_limit hν N x y)).norm
  filter_upwards [Coarse.eventually_total hν atTop s, Coarse.eventually_total hν atTop a,
    Coarse.eventually_total hν atTop b] with p hp hpa hpb
  have hbits (i : Bit) (hi : i ∈ s \ u) : i.1 ∈ B ∧ d ≤ i.2 := by
    obtain ⟨his, hiu⟩ := Finset.mem_sdiff.mp hi
    have hiB : i.1 ∈ B := by
      by_contra h
      exact hiu (Finset.mem_filter.mpr ⟨his, h⟩)
    exact ⟨hiB, le_of_not_gt fun hd => Finset.disjoint_left.mp hs his (mem_block.mpr ⟨hiB, hd⟩)⟩
  have hsub : s \ u ⊆ block p.2.2 B \ block d B := by
    intro i hi
    obtain ⟨his, _⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨mem_block.mpr ⟨(hbits i hi).1, (mem_block.mp (hp his)).2⟩,
      Finset.disjoint_left.mp hs his⟩
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg (f := toll) hsub (fun i _ _ => toll_nonneg i)).trans
    (toll_sum B p.2.2 d)
  have hx := smooth_cylinder (B := B) hpa x ha
  have hy := smooth_cylinder (B := B) hpb y hb
  rw [Coarse.act_of_subset M hp, Coarse.act_of_subset N (hu.trans hp)]
  refine (hr hp (sampleAtom p x) (sampleAtom p y) hx.1 hy.1 ?_ ?_).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))
  · intro i hi
    simpa only [mul_one] using hx.2 i _ (hbits i hi).1 (hbits i hi).2
  · intro i hi
    simpa only [mul_one] using hy.2 i _ (hbits i hi).1 (hbits i hi).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
