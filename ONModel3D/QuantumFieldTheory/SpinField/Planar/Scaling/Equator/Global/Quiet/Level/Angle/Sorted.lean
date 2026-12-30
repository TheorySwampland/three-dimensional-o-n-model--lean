module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Geometry
import Mathlib.Data.Fin.Tuple.Sort

/-! A finite product of translated plane windows at distinct positive times
gives an ordered test once the slabs are sufficiently thin and the factors
are sorted in time. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory
open QFTInfra.Foundation
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Rigid.Special.Axis.MagneticNet (independentSlab)
open Rigid.Special.Axis.Probe (Letter)
open Recovery.Plane (space project planeSpace)
open UniqueCFT (OrderedTest)
open scoped Topology InnerProductSpace

variable {m : ℕ} (b : Fin m → Letter) (s : Fin m → ℝ)

theorem slab_order (hs : ∀ i, 0 < s i) (ho : StrictMono s) :
    ∀ᶠ n in atTop, ∃ v : OrderedTest m, ∀ i,
      swapTest (v.f i) = independentSlab n (b i).level (s i) (b i).point.2 := by
  let f (n : ℕ) (i : Fin m) := swapTest (independentSlab n (b i).level (s i) (b i).point.2)
  have htime {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
      ∀ᶠ n in atTop, ∀ x ∈ tsupport ⇑(f n i), |x 0 - s i| < ε := by
    filter_upwards [PlaneWord.placed_time_support (fun j => (b j).plane_smooth)
      (fun j => (b j).plane_compact) hε s i] with n hn x hx
    rw [← swapPoint_zero x]
    exact hn _ (by rwa [show f n i = swapTest _ from rfl,swapTest_support] at hx)
  have hpos (i : Fin m) : ∀ᶠ n in atTop, ∀ x ∈ tsupport ⇑(f n i), 0 < x 0 := by
    filter_upwards [htime (hs i) i] with n hn x hx
    linarith only [(abs_lt.mp (hn x hx)).1]
  have hpair (i j : Fin m) : ∀ᶠ n in atTop, i < j →
      ∀ x ∈ tsupport ⇑(f n i), ∀ y ∈ tsupport ⇑(f n j), x 0 < y 0 := by
    by_cases hij : i < j
    · have hp := half_pos (sub_pos.mpr (ho hij))
      filter_upwards [htime hp i,htime hp j] with n hi hj _ x hx y hy
      linarith only [(abs_lt.mp (hi x hx)).2,(abs_lt.mp (hj y hy)).1]
    · exact .of_forall fun _ h => absurd h hij
  filter_upwards [eventually_all.mpr hpos,
    eventually_all.mpr (fun i => eventually_all.mpr (hpair i))] with n hn hm
  have hc (i : Fin m) : HasCompactSupport ⇑(f n i) :=
    swapTest_compact (PlaneWord.placed_compact (fun j => (b j).plane_smooth)
      (fun j => (b j).plane_compact) n s i)
  exact ⟨⟨f n,hc,hn,hm⟩,fun i => swapTest_swapTest _⟩

variable {Q : FieldLaw 2} {hQ : FirstZero.RegularLaw Q} {u : space Q}

theorem sorted_zero (h : ∀ l : Fin m → Fin 2, ∀ v : OrderedTest m,
    ⟪u,project Q (sampleWord hQ l v)⟫_ℂ = 0)
    (hs : ∀ i, 0 < s i) (hi : Function.Injective s) :
    ∀ᶠ n in atTop, (∫ w, star (u.val w) * ((∏ i, w (componentTest (b i).color
      (independentSlab n (b i).level (s i) (b i).point.2)) : ℝ) : ℂ) ∂Q.toMeasure) = 0 := by
  let e := Tuple.sort s
  have ho : StrictMono (s ∘ e) :=
    (Tuple.monotone_sort s).strictMono_of_injective (hi.comp e.injective)
  filter_upwards [slab_order (b ∘ e) (s ∘ e) (fun i => hs (e i)) ho] with n hn
  obtain ⟨v,hv⟩ := hn
  let l := fun i => (b (e i)).color
  refine Eq.trans ?_ (h l v)
  change _ = ⟪u,(planeSpace Q).orthogonalProjectionOnto _⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sampleWord_ae hQ l v] with w hw
  have he : wordValue l v w = ∏ i, w (componentTest (b i).color
      (independentSlab n (b i).level (s i) (b i).point.2)) := by
    unfold wordValue
    simp_rw [hv]
    exact Equiv.prod_comp e (fun i => w (componentTest (b i).color
      (independentSlab n (b i).level (s i) (b i).point.2)))
  rw [RCLike.inner_apply,starRingEnd_apply,hw,he,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
