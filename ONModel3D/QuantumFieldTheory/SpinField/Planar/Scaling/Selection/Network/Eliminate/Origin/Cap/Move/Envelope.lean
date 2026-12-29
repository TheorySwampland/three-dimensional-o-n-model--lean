module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Move
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A compact smooth envelope for all coefficients of the moving cap. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open MeasureTheory Critical QFTInfra.Foundation QFTInfra.CFT
open Stress.Multiple.Expansion.Window
open Stress.Geometry (radius_pos continuous_radius)
open Stress.Insertion.Radial (inv_ne inv_twice inv_continuousAt)
open scoped Topology

variable {ι : Type} (A : Table ι) (Δ S : ℝ) (hA : A.compact)
    (hsupport : ∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → S < radius x ∧ x 0 ≠ 0)

private theorem offset_continuous : Continuous (offset S) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = 2
  · subst j
    simp only [offset, Pi.single_eq_same]
    fun_prop
  · simp only [offset, Pi.single_eq_of_ne hj]
    exact continuous_const

include hA hsupport in
private theorem transported_value (t : ℝ) (j : ι) (k : Fin (A.term j).n) (x : Point 2) :
    ((move A Δ S t).term j).f k (transport S t x) =
      (radius (transport S t x) ^ (2*Δ-6) * radius (inversion x) ^ (2*Δ-6)) *
        (A.term j).f k x := by
  let f := (A.term j).f k
  have hf : UniqueCFT.Kelvin.Good f :=
    ⟨hA j k, fun hz => (hsupport j k 0 hz).2 rfl⟩
  let g := placeTest Δ unitWidth (offset S t) (kelvin Δ f)
  have hg : UniqueCFT.Kelvin.Good g := by
    have hi := (kelvin_acts Δ).good hf
    refine ⟨placeTest_compact Δ unitWidth (offset S t) hi.1, fun hn => ?_⟩
    obtain ⟨z, hz, he⟩ := placeTest_support Δ unitWidth (offset S t) hi.1 hn
    obtain ⟨y, hy, rfl⟩ := (kelvin_acts Δ).support hf hz
    change unitWidth.val • inversion y + offset S t = 0 at he
    apply shifted_ne S (hsupport j k y hy).2 t
    simpa only [unitWidth, one_smul] using he
  change kelvin Δ g (transport S t x) = _
  rw [kelvin_acts Δ _ hg]
  have hback : UniqueCFT.Kelvin.inv (transport S t x) = inversion x + offset S t :=
    inv_twice _
  rw [hback]
  change radius (transport S t x) ^ (2*Δ-6) *
    placeTest Δ unitWidth (offset S t) (kelvin Δ f) (inversion x + offset S t) = _
  rw [placeTest_unit, kelvin_acts Δ _ hf]
  have hback' : UniqueCFT.Kelvin.inv (inversion x) = x := inv_twice x
  rw [hback', Stress.Geometry.interaction_radius, mul_assoc]

variable [Fintype ι]

include hA hsupport in
theorem envelope (hS : 0 < S) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j (k : Fin (A.term j).n) y,
        |((move A Δ S t).term j).f k y| ≤ g y := by
  classical
  let K : Set (Point 2) := ⋃ j, ⋃ k : Fin (A.term j).n, tsupport ⇑((A.term j).f k)
  have hK : IsCompact K :=
    isCompact_iUnion fun j => isCompact_iUnion fun k => (hA j k).isCompact
  have hmem (j : ι) (k : Fin (A.term j).n) :
      tsupport ⇑((A.term j).f k) ⊆ K :=
    fun _ h => Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k,h⟩⟩
  have hgeom (x : Point 2) (hx : x ∈ K) : S < radius x ∧ x 0 ≠ 0 := by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hj
    exact hsupport j k x hk
  let D : Set (ℝ × Point 2) := Set.Icc (0 : ℝ) 1 ×ˢ K
  have hD : IsCompact D := isCompact_Icc.prod hK
  let G (p : ℝ × Point 2) := transport S p.1 p.2
  let I (p : ℝ × Point 2) := inversion p.2
  have hn (p : ℝ × Point 2) (hp : p ∈ D) : p.2 ≠ 0 :=
    fun he => (hgeom _ hp.2).2 (congrFun he 0)
  have hcI : ContinuousOn I D := fun p hp =>
    ((inv_continuousAt (hn p hp)).comp continuousAt_snd).continuousWithinAt
  have hcshift : ContinuousOn (fun p : ℝ × Point 2 => I p + offset S p.1) D :=
    hcI.add ((offset_continuous S).comp continuous_fst).continuousOn
  have hcG : ContinuousOn G D := fun p hp => by
    have hh : ContinuousAt inversion ((fun q : ℝ × Point 2 => I q + offset S q.1) p) :=
      inv_continuousAt (shifted_ne S (hgeom _ hp.2).2 p.1)
    exact hh.comp_continuousWithinAt (f := fun q => I q + offset S q.1) (x := p) (hcshift p hp)
  let E := G '' D
  have hE : IsCompact E := hD.image_of_continuousOn hcG
  let U : Set (Point 2) := {y | S/2 < radius y}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_radius
  have hEU : E ⊆ U := by
    rintro y ⟨p,hp,rfl⟩
    exact transport_radius S hS hp.1 (hgeom _ hp.2).1 (hgeom _ hp.2).2
  have hweight (F : ℝ × Point 2 → Point 2) (hF : ContinuousOn F D)
      (hF₀ : ∀ p ∈ D, F p ≠ 0) : ContinuousOn (fun p => radius (F p) ^ (2*Δ-6)) D := by
    intro p hp
    have hh : ContinuousAt (fun x : ℝ => x ^ (2*Δ-6)) (radius (F p)) :=
      Real.continuousAt_rpow_const _ _ (.inl (radius_pos (hF₀ p hp)).ne')
    have hr : ContinuousWithinAt (fun q => radius (F q)) D p :=
      continuous_radius.continuousAt.comp_continuousWithinAt (f := F) (x := p) (hF p hp)
    exact hh.comp_continuousWithinAt (f := fun q => radius (F q)) (x := p) hr
  let W (p : ℝ × Point 2) := radius (G p) ^ (2*Δ-6) * radius (I p) ^ (2*Δ-6)
  have hcW : ContinuousOn W D := (hweight G hcG (fun p hp =>
    inv_ne (shifted_ne S (hgeom _ hp.2).2 p.1))).mul (hweight I hcI (fun p hp => inv_ne (hn p hp)))
  obtain ⟨C,hC⟩ := hD.exists_bound_of_continuousOn hcW
  let J (j : ι) : ℝ := ∑ k : Fin (A.term j).n, SchwartzMap.seminorm ℝ 0 0 ((A.term j).f k)
  let B : ℝ := ∑ j, J j
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hb (j : ι) (k : Fin (A.term j).n) (x : Point 2) : |(A.term j).f k x| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (SchwartzMap.norm_le_seminorm ℝ ((A.term j).f k) x).trans
      ((Finset.single_le_sum (fun _ _ => apply_nonneg _ _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := J) (fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
          (Finset.mem_univ j)))
  obtain ⟨V, hV, hEV, _, hVc⟩ := exists_open_between_and_isCompact_closure hE hU hEU
  obtain ⟨b,hbsm,hbr,hbs,hbOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hE.isClosed hEV
  let M := max C 0 * B
  have hM : 0 ≤ M := mul_nonneg (le_max_right _ _) hB
  let f (y : Point 2) := M * b y
  have hfs : tsupport f ⊆ closure V := by
    apply closure_mono
    intro y hy
    rw [← hbs]
    exact fun hz => hy (by simp only [f, hz, mul_zero])
  have hf : HasCompactSupport f := hVc.of_isClosed_subset (isClosed_tsupport _) hfs
  refine ⟨hf.toSchwartzMap (contDiff_const.mul hbsm), hf, ?_⟩
  intro t ht j k y
  change |((move A Δ S t).term j).f k y| ≤ M * b y
  by_cases hy : y ∈ tsupport ⇑(((move A Δ S t).term j).f k)
  · obtain ⟨x, hx, rfl⟩ := move_image A Δ S hA hsupport t j k hy
    have hp : (t,x) ∈ D := ⟨ht,hmem j k hx⟩
    have he : transport S t x ∈ E := ⟨(t,x),hp,rfl⟩
    rw [(hbOne _).mp he, mul_one, transported_value A Δ S hA hsupport, abs_mul]
    have hw : |W (t,x)| ≤ max C 0 := by
      rw [← Real.norm_eq_abs]
      exact (hC (t,x) hp).trans (le_max_left _ _)
    exact mul_le_mul hw (hb j k x) (abs_nonneg _) (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
    exact mul_nonneg hM (hbr ⟨y,rfl⟩).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
