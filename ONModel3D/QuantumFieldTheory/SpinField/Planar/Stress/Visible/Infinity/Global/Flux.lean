module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Plane.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Clear
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Locality of the flux outside the marked points -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor.Global

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

section

open Sphere (Reading)
open scoped Classical

variable {m : ℕ} {l : Fin m → Fin 2} {y : Config 2 m} {T : Moving} {F : Reading}
    {x p : Point 2} {r R Δ : ℝ} {g k : RealTest} {a : Fin 3}

/-- The test may be nonzero at any of the marked points. Its derivative
has to vanish on a neighborhood of each such point. -/
structure Flat (y : Config 2 m) (g : RealTest) : Prop where
  compact : HasCompactSupport ⇑g
  center : ∃ c : ℝ, ∀ᶠ x in 𝓝 (0 : Point 2), g x = c
  point : ∀ i, ∃ c : ℝ, ∀ᶠ x in 𝓝 (y i), g x = c

theorem Flat.apart (hg : Flat y g) (hy : Function.Injective (withCenter y)) (hx : x ∈ rim g) :
    Function.Injective (withCenter (Fin.cons x y)) := by
  refine Compact.injective_withCenter_cons.mpr ⟨?_,?_,hy⟩
  · rintro rfl
    obtain ⟨_,h⟩ := hg.center
    exact outside_rim h hx
  · intro i he
    subst x
    obtain ⟨_,h⟩ := hg.point i
    exact outside_rim h hx

theorem Flat.vanish (hg : Flat y g) (hy : Function.Injective (withCenter y))
    (hx : ¬Function.Injective (withCenter (Fin.cons x y))) (a : Fin 3) :
    traction g a x = 0 :=
  traction_zero a (fun h => hx (hg.apart hy h))

theorem Flat.integrable (hg : Flat y g) (hT : Regular T) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) (a : Fin 3) :
    Integrable (fun x => T m (traction g a x) l x y) := by
  have hc : IsCompact (rim g) :=
    hg.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) (rim_subset g)
  have hi := hT.continuousOn l (traction_continuous g a).continuousOn
    (fun x _ => traction_symm ..) (fun _ hx => hg.apart hy hx)
  refine (hi.integrableOn_compact hc).integrable_of_forall_notMem_eq_zero ?_
  intro x hx
  rw [traction_zero a hx,hT.zero]

theorem traction_sub (g k : RealTest) (a : Fin 3) (x : Point 2) :
    traction (g-k) a x = traction g a x - traction k a x := by
  ext i j
  simp only [traction,Matrix.of_apply,map_sub,sub_apply,Matrix.sub_apply]
  ring

theorem flux_sub (hT : Regular T) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) (a : Fin 3) (hg : Flat y g) (hk : Flat y k) :
    localFlux T l y (g-k) a = localFlux T l y g a - localFlux T l y k a := by
  unfold localFlux
  rw [← integral_sub (hg.integrable hT l hy a) (hk.integrable hT l hy a)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : Function.Injective (withCenter (Fin.cons x y))
  · obtain ⟨L,hL⟩ := hT.linear l x y hx
    rw [hL _ (traction_symm ..),hL _ (traction_symm ..),hL _ (traction_symm ..),
      traction_sub,map_sub]
  rw [traction_sub,hg.vanish hy hx,hk.vanish hy hx,sub_zero,hT.zero,sub_zero]

theorem traction_sum {ι : Type} [Fintype ι] (f : ι → RealTest) (a : Fin 3) (x : Point 2) :
    traction (∑ i, f i) a x = ∑ i, traction (f i) a x := by
  ext j k
  simp only [traction,Matrix.of_apply,map_sum,sum_apply,Matrix.sum_apply,Finset.sum_mul,
    ← Finset.sum_add_distrib,Finset.sum_div]

theorem flux_sum (hT : Regular T) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) (a : Fin 3)
    {ι : Type} [Fintype ι] (f : ι → RealTest) (hf : ∀ i, Flat y (f i)) :
    localFlux T l y (∑ i, f i) a = ∑ i, localFlux T l y (f i) a := by
  unfold localFlux
  rw [← integral_finsetSum _ (fun i _ => (hf i).integrable hT l hy a)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : Function.Injective (withCenter (Fin.cons x y))
  · obtain ⟨L,hL⟩ := hT.linear l x y hx
    simp_rw [hL _ (traction_symm _ _ _)]
    rw [traction_sum,map_sum]
  rw [traction_sum]
  simp only [fun i => (hf i).vanish hy hx a,Finset.sum_const_zero,hT.zero]

end

section

open Sphere (Reading)
open scoped Classical

variable {m : ℕ} {l : Fin m → Fin 2} {y : Config 2 m} {T : Moving} {F : Reading}
    {x p : Point 2} {r R Δ : ℝ} {g k : RealTest} {a : Fin 3}

open scoped Manifold

theorem small_ball (y : Config 2 m) (hp : p ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ d < radius p ∧ ∀ i, y i ≠ p → d < radius (y i-p) := by
  have h : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i, y i ≠ p → d < radius (y i-p) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : y i = p
    · exact .of_forall fun _ e => (e hi).elim
    filter_upwards [Ioo_mem_nhdsGT (Geometry.radius_pos (sub_ne_zero.mpr hi))]
      with d hd _ using hd.2
  obtain ⟨d,hd,hb⟩ := (h.and (Ioo_mem_nhdsGT (Geometry.radius_pos hp))).exists
  exact ⟨d,hb.1,hb.2,hd⟩

theorem flat_inside (hg : Inside g p r) (hp : r < radius p)
    (hy : ∀ i, r < radius (y i-p)) : Flat y g := by
  have ha (z) (hz : r < radius (z-p)) : ∀ᶠ x in 𝓝 z, g x = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hz.not_ge
      (show radius (z-p) < r from hg h).le)
  refine ⟨hg.compact, ⟨0,ha _ ?_⟩,fun i => ⟨0,ha _ (hy i)⟩⟩
  rwa [zero_sub,Geometry.radius_neg]

/-- Compact support, including its boundary, is covered by finitely many
empty balls. Multiplication by the partition functions preserves the
strict support conditions in the local conservation law. -/
theorem remove (h : Law punctured Δ F T) (hT : Regular T)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y)) (a : Fin 3)
    (hg : HasCompactSupport ⇑g)
    (ho : ∀ᶠ x in 𝓝 (0 : Point 2), g x = 0)
    (hz : ∀ i, ∀ᶠ x in 𝓝 (y i), g x = 0) :
    localFlux T l y g a = 0 := by
  let K := tsupport ⇑g
  have h0 : (0:Point 2) ∉ K := notMem_tsupport_iff_eventuallyEq.mpr ho
  have hn (i) : y i ∉ K := notMem_tsupport_iff_eventuallyEq.mpr (hz i)
  have hv (p : K) : ∃ d : ℝ, 0 < d ∧ d < radius p.val ∧
      ∀ i, d < radius (y i-p.val) := by
    obtain ⟨d,hd,hp,hs⟩ := small_ball y
      (show p.val ≠ 0 from fun he => h0 (he ▸ p.property))
    exact ⟨d,hd,hp,fun i => hs i fun he => hn i (he.symm ▸ p.property)⟩
  choose d hd hp hs using hv
  let U (p : K) : Set (Point 2) := {z | radius (z-p.val) < d p}
  have hu (p : K) : IsOpen (U p) :=
    isOpen_lt (Geometry.continuous_radius.comp (continuous_id.sub continuous_const))
      continuous_const
  have hcov : K ⊆ ⋃ p : K, U p := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨z,hz⟩,?_⟩
    change radius (z-z) < d ⟨z,hz⟩
    simpa [radius] using hd ⟨z,hz⟩
  obtain ⟨s,hs'⟩ := hg.isCompact.elim_finite_subcover U hu hcov
  obtain ⟨φ,hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Point 2)
    (isClosed_tsupport ⇑g) (fun i : s => U i.val) (fun i => hu i.val) fun z hz => by
      obtain ⟨p,hp,hz⟩ := Set.mem_iUnion₂.mp (hs' hz)
      exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hz⟩
  let f (i : s) : RealTest := (hg.mul_left (f := ⇑(φ i))).toSchwartzMap
    ((φ i).contMDiff.contDiff.mul (g.smooth ⊤))
  have he (i : s) (z : Point 2) : f i z = φ i z * g z := rfl
  have hsum : ∑ i, f i = g := by
    apply SchwartzMap.ext
    intro z
    simp only [sum_apply,he,← Finset.sum_mul]
    by_cases hzero : g z = 0
    · rw [hzero,mul_zero]
    have h1 := φ.sum_eq_one (subset_tsupport _ hzero)
    rw [finsum_eq_sum_of_fintype] at h1
    rw [h1,one_mul]
  have hfi (i : s) : Inside (f i) i.val.val (d i.val) :=
    (tsupport_mul_subset_left (f := ⇑(φ i)) (g := ⇑g)).trans (hφ i)
  obtain ⟨hy',hy0⟩ := centered_iff.mp hy
  rw [← hsum, flux_sum hT l hy a _ (fun i => flat_inside (hfi i) (hp _) (hs _))]
  exact Finset.sum_eq_zero fun i _ =>
    h.empty l y hy' hy0 a (f i) i.val.val _ (hd _) (away_origin (hp _)) (hfi i) (hs _)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor.Global
end
