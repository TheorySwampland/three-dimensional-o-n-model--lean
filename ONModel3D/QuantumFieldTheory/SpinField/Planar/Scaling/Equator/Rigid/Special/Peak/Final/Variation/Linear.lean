module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Mask
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the raw field integral as a linear reading. For a masked scalar the
background and the varying signal are both read outside the same hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Price (Hole)
open Equator.Quiet.Profile.Insertion (cut_one)
open Source.Expansion (compact single_test direct_test avoids)

def test (F : Frame) (f g : Point 2 → ℝ) (Y : Observable) (u : Point 2 → ℝ) (t : ℝ) :=
  Source.Expansion.raw F (affine f g t) (Y * F.field u)

theorem raw_reader {Y : Observable} (h : Segment F f g B M) (hy : IsBoundedObservable Y)
    (hK : 0 ≤ K) (hs : ∀ {H u}, Signal R H u → Series (K*H) (test F f g Y u)) :
    Reader R K (test F f g Y) := by
  refine ⟨hK,fun {u v} hu hv t => ?_,fun u a t => ?_,hs⟩
  · have hw := Frame.covered_weight h.smooth (compact h.base h.direction t)
    have hi := (hy.mul (Frame.covered_field h.smooth hu)).mul hw
    have hj := (hy.mul (Frame.covered_field h.smooth hv)).mul hw
    simp only [test,Frame.field_sub h.smooth hu.integrable hv.integrable,mul_sub,
      Source.Expansion.raw,Pi.sub_apply,sub_mul]
    exact integral_sub (hi.integrable _) (hj.integrable _)
  simp only [test,Source.Deformation.field_scale,mul_smul_comm,Source.Expansion.raw,Pi.smul_apply,
    smul_eq_mul,mul_assoc,integral_const_mul]

def blankTest (F : Frame) (f g : Point 2 → ℝ) (r : ℝ) (q : Hole) (u : Point 2 → ℝ) :=
  test F (F.blank r q.x f) (F.blank r q.x g) q.value (F.blank r q.x u)

theorem blank_reader {q : Hole} (h : Segment F f g B M) (hK : 0 ≤ K)
    (hs : ∀ {H u}, Signal R H u → Series (K*H) (blankTest F f g r q u)) :
    Reader R K (blankTest F f g r q) := by
  have he := h.blank r q.x
  have hy := q.bounded.translate q.x
  refine ⟨hK,fun {u v} hu hv t => ?_,fun u a t => ?_,hs⟩
  · have hw := Frame.covered_weight he.smooth (compact he.base he.direction t)
    have hi := (hy.mul (Frame.covered_field h.smooth (hu.sub (hu.removed F r q.x)))).mul hw
    have hj := (hy.mul (Frame.covered_field h.smooth (hv.sub (hv.removed F r q.x)))).mul hw
    have hd : F.blank r q.x (u-v) = F.blank r q.x u - F.blank r q.x v := by
      funext x
      simp only [Frame.blank,Pi.sub_apply,Frame.removed]
      ring
    have hb : CompactSource (F.blank r q.x u) := hu.sub (hu.removed F r q.x)
    have hc : CompactSource (F.blank r q.x v) := hv.sub (hv.removed F r q.x)
    simp only [blankTest,test,hd,Frame.field_sub h.smooth hb.integrable hc.integrable,mul_sub,
      Source.Expansion.raw,Pi.sub_apply,sub_mul]
    exact integral_sub (hi.integrable _) (hj.integrable _)
  have hd : F.blank r q.x (a • u) = a • F.blank r q.x u := by
    funext x
    simp only [Frame.blank,Pi.sub_apply,Frame.removed,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [blankTest,test,hd,Source.Deformation.field_scale,mul_smul_comm,Source.Expansion.raw,
    Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem blank_cover {q : Hole} (hq : F.Fits q r) (hr : 0 < r) (hu : CompactSource u) :
    ∃ T, F.CoversField (F.blank r q.x u) T ∧ Disjoint T q.guard := by
  obtain ⟨D,hd⟩ := F.covers_compact (hu.sub (hu.removed F r q.x)).compact
  refine ⟨D \ q.guard,fun x hx z hz => Finset.mem_sdiff.mpr ⟨hd x hx z hz,fun he => ?_⟩,
    Finset.disjoint_left.mpr (fun _ hi => (Finset.mem_sdiff.mp hi).2)⟩
  have hl : dist x (F.position q.x) ≤ r := by
    rw [dist_comm] at hz
    exact (dist_triangle _ (F.position z) _).trans
      ((add_le_add hz le_rfl).trans ((add_comm ..).le.trans (hq.close he)))
  rw [dist_eq_norm] at hl
  exact hx (by simp only [Frame.blank,Frame.removed,Pi.sub_apply,cut_one hr hl,mul_one,sub_self])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
