module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sensor.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring

/-! Each root in the moving region and the magnetic leg can
be read on disjoint walls before predicting their product.
Summation then pays just the physical volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open MeasureTheory QFTInfra.Foundation Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Response.Support (patch mem_patch)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : Grid.Law} {n : ℕ} {h : ℝ} {x : Point 2}
open Rigid.Special.WallFilter
open Response.Root (Scale)
open Selection.Network.Eliminate.Origin.Cap.Law
variable {A α κ K D : ℝ} {k r : ℕ} {R : Finset Site}
    {F G : Site → Observable}

open Thermal.Exclusion.Wall.Prediction (Pin pin)

structure Fee (n : ℕ) (F : Site → Observable) (C : ℝ) : Prop where
  bounded : ∀ a, IsBoundedObservable (F a)
  localize : ∀ a, DependsOn (F a) (box (inner n) : Set Site)
  price : ∀ a ∈ box (3*n), prediction (F a) (inner n) ≤ C

theorem Fee.add (hf : Fee n F K) (hg : Fee n G D) : Fee n (F+G) (K+D) :=
  ⟨fun a => (hf.bounded a).add (hg.bounded a),fun a _ _ e =>
    congrArg₂ (· + ·) (hf.localize a e) (hg.localize a e),
    fun a ha => (prediction_add_le (hf.bounded a) (hg.bounded a) _).trans
      (add_le_add (hf.price a ha) (hg.price a ha))⟩

theorem Fee.mono (hf : Fee n F K) (h : K ≤ D) : Fee n F D :=
  ⟨hf.bounded,hf.localize,fun a ha => (hf.price a ha).trans h⟩

theorem restrict_add (R : Finset Site) (F G : Site → Observable) :
    restrict R (F+G) = restrict R F + restrict R G := by
  funext a
  by_cases ha : a ∈ R <;> simp [restrict,ha]

theorem Fee.assemble (hf : Fee n F K) (R : Finset Site) :
    IsBoundedObservable (Score.assemble n (restrict R F)) :=
  Score.assemble_bounded (bounded_restrict R hf.bounded) n

theorem Fee.marked {C : ℝ} {Y : Observable} (hf : Fee n F K) (hK : 0 ≤ K)
    (hC : 0 < C) (hc : Pin C) (hr : Room n) (hw : 16*n ≤ r)
    (hR : R ⊆ Count.annulus (inner n)) (hb : IsBoundedObservable Y)
    (hs : DependsOn Y (box (inner n) : Set Site)) (hy : prediction Y (inner n) ≤ D) :
    prediction (Score.assemble n (restrict R F) * Y) r ≤ 729 * (C^2 * (K*D)) := by
  have hn : 0 < n := by have := hr.inner_le; have := hr.inner_pos; omega
  have hD := (prediction_nonneg _ _).trans hy
  rw [Score.assemble,smul_mul_assoc,Finset.sum_mul,prediction_smul,
    abs_of_pos (pow_pos (mesh n).property 3)]
  refine (mul_le_mul_of_nonneg_left (prediction_finsetSum_le r _
    (fun a => ((bounded_restrict R hf.bounded a).translate a).mul hb) _)
    (pow_nonneg (mesh n).property.le 3)).trans (Score.sum_price hn (by positivity) ?_)
  intro a ha
  by_cases ht : a ∈ R
  · rw [restrict,ite_eq_left ht]
    refine (Rigid.Special.Source.Flux.two_price hC hc hr.inner_pos (hr.outer hw)
      (hR ht) (hf.bounded a) hb (hf.localize a) hs).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hf.price a ha) hy (prediction_nonneg _ _) hK) (sq_nonneg _)
  rw [restrict,ite_eq_right ht]
  change prediction ((0 : Observable) * Y) r ≤ _
  rw [zero_mul]
  have he : prediction (0 : Observable) r = 0 := by
    simpa only [zero_smul,abs_zero,zero_mul] using prediction_smul 0 (0 : Observable) r
  rw [he]
  positivity

theorem marked_price (hν : IsFreeBoundaryState betaChi ν) (hp : Parameters α κ) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {K : ℝ} {F : Site → Observable} {R : Finset Site} {x : Point 2} {r : ℕ},
        Fee n F K → 0 ≤ K → 16*n ≤ r → R ⊆ Count.annulus (inner n) →
        ‖x‖ ≤ 1/16384 → ∀ d,
          prediction (Score.assemble n (restrict R F) * signal z (mesh n) h x d) r ≤ C * K := by
  obtain ⟨H,hH,hc⟩ := pin Current.bounded_twist
  obtain ⟨D,hD,hs⟩ := sensor_price hν
  have hh := reportScale_bound hp.alpha hp.kappa
  refine ⟨729 * H^2 * D,by positivity,?_⟩
  filter_upwards [room,hs,hp.length.eventually_ge_atTop 1,
    hh.tendsto_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/131072)]
    with n hr hg hℓ hu h z K F R x r hf hK hw hR hx d
  obtain ⟨hb,ht,hy⟩ := hg hx (reportScale_pos ..) hu hℓ d
  exact (hf.marked hK hH hc hr hw hR hb ht hy).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
