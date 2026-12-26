module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import Mathlib.Basic.Real.Pointwise
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Nonnegative increments stay in the prescribed region. A common
smooth cutoff equals one on an open neighborhood of both supports.
Including a point of the region ensures a nonzero cutoff even when
the two original sources vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical QFTInfra.Foundation MeasureTheory

variable {D : Set (Point 2)} {A B : Source} {t : ℝ}

theorem GaussianProbe.ne_zero {p : RealTest} (hp : GaussianProbe p) : p ≠ 0 := by
  have h : 0 < p 0 := by rw [hp]; positivity
  intro he
  rw [he, zero_apply] at h
  exact h.false

theorem SupportedIn.zero (D : Set (Point 2)) : SupportedIn D 0 := by
  intro i
  refine ⟨fun _ => le_rfl, HasCompactSupport.zero, ?_⟩
  change tsupport (0 : Point 2 → ℝ) ⊆ D
  rw [tsupport_zero]
  exact Set.empty_subset _

theorem SupportedIn.add (ha : SupportedIn D A) (hb : SupportedIn D B) :
    SupportedIn D (A + B) :=
  fun i => ⟨fun x => add_nonneg ((ha i).1 x) ((hb i).1 x),
    (ha i).2.1.add (hb i).2.1,
    (tsupport_add ⇑(A i) ⇑(B i)).trans (Set.union_subset (ha i).2.2 (hb i).2.2)⟩

theorem SupportedIn.smul (ha : SupportedIn D A) (ht : 0 ≤ t) : SupportedIn D (t • A) :=
  fun i => ⟨fun x => mul_nonneg ht ((ha i).1 x),
    (ha i).2.1.smul_left (f := fun _ => t),
    (tsupport_smul_subset_right (fun _ => t) ⇑(A i)).trans (ha i).2.2⟩

theorem size_nonneg (A : Source) : 0 ≤ size A := by
  refine Finset.sum_nonneg fun i _ => add_nonneg (integral_nonneg fun _ => abs_nonneg _) ?_
  exact Real.sSup_nonneg fun _ ⟨x,hx⟩ => hx ▸ abs_nonneg _

theorem size_smul (ht : 0 ≤ t) (A : Source) : size (t • A) = t * size A := by
  rw [size, size, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
    integral_const_mul, mul_add]
  exact congrArg (_ + ·) (Real.mul_iSup_of_nonneg ht (fun x => |A i x|)).symm

@[simp] theorem size_zero : size 0 = 0 := by
  simpa only [zero_smul, zero_mul] using size_smul (le_refl (0 : ℝ)) (0 : Source)

theorem sup_bdd (f : RealTest) : BddAbove (Set.range fun x => |f x|) := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 f, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact SchwartzMap.norm_le_seminorm ℝ f y

theorem sup_bound (f : RealTest) (x : Point 2) :
    |f x| ≤ sSup (Set.range fun y => |f y|) :=
  le_csSup (sup_bdd f) (Set.mem_range_self x)

theorem size_add_le (A B : Source) : size (A + B) ≤ size A + size B := by
  rw [size, size, size, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [add_add_add_comm]
  refine add_le_add ?_ ?_
  · have ha : Integrable (fun x => |A i x|) := (A i).integrable.abs
    have hb : Integrable (fun x => |B i x|) := (B i).integrable.abs
    rw [← integral_add ha hb]
    exact integral_mono ((A i + B i).integrable.abs) (ha.add hb)
      (fun x => abs_add_le (A i x) (B i x))
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact (abs_add_le (A i x) (B i x)).trans
      (add_le_add (sup_bound (A i) x) (sup_bound (B i) x))

theorem reserve (ho : IsOpen D) (hne : D.Nonempty) (ha : SupportedIn D A) :
    ∃ W : RealTest, SupportedIn D (fun _ => W) ∧ W ≠ 0 ∧
      ∃ U : Set (Point 2), IsOpen U ∧ (∀ i, tsupport ⇑(A i) ⊆ U) ∧ ∀ x ∈ U, W x = 1 := by
  obtain ⟨a,had⟩ := hne
  let K := insert a (⋃ i, tsupport ⇑(A i))
  have hk : IsCompact K := (isCompact_iUnion fun i => (ha i).2.1.isCompact).insert a
  have hkd : K ⊆ D := Set.insert_subset_iff.mpr ⟨had, Set.iUnion_subset fun i => (ha i).2.2⟩
  obtain ⟨U,hu,hku,hud,hcu⟩ := exists_open_between_and_isCompact_closure hk ho hkd
  obtain ⟨V,hv,huv,hvd,hcv⟩ := exists_open_between_and_isCompact_closure hcu ho hud
  obtain ⟨f,hd,hr,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv hcu.isClosed huv
  have hsf : tsupport f = closure V := congrArg closure hs
  have hcf : HasCompactSupport f := by
    change IsCompact (tsupport f)
    rwa [hsf]
  let W : RealTest := hcf.toSchwartzMap hd
  have hw (x) (hx : x ∈ U) : W x = 1 := (he x).mp (subset_closure hx)
  refine ⟨W, fun _ => ⟨fun x => (hr (Set.mem_range_self x)).1, hcf, hsf.subset.trans hvd⟩,
    ?_, U, hu, fun i => ?_, hw⟩
  · have heq := hw a (hku (Set.mem_insert a _))
    intro hw0
    rw [hw0, zero_apply] at heq
    exact zero_ne_one heq
  · exact (Set.subset_iUnion (fun j => tsupport ⇑(A j)) i).trans
      ((Set.subset_insert _ _).trans hku)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
