module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Overflow

/-! Collect the endpoint sum on the finite graph before comparing full
terminal readings. The endpoint window may depend on the marked site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

open Prediction (observedSites)

variable {ν : Law} {V : Annulus} {N j k : ℕ} {τ : ℝ}

theorem site_sum {D : Finset Site} (hD : D ⊆ box N) (f : Site → ℝ≥0∞) :
    (∑ x ∈ D, f x) = ∑ x ∈ observedSites (box N) D, f x.val := by
  symm
  exact Finset.sum_bij (fun y _ => y.val) (fun y hy => (Prediction.mem_observedSites _ _ _).mp hy)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => ⟨⟨y,hD hy⟩,(Prediction.mem_observedSites _ _ _).mpr hy,rfl⟩) (fun _ _ => rfl)

theorem sum_weight (D : Finset Site) (f : ↥(box N) → ℝ≥0∞) :
    (∑ x, weight D x * f x) = ∑ x ∈ observedSites (box N) D, f x := by
  simp only [weight,observedSites,Finset.sum_filter,ite_mul,one_mul,zero_mul]

theorem window_sum (hN : 2^j ≤ N) (f : Site × Site → ℝ≥0∞) :
    (∑ e ∈ Contact.window j, f e) =
      ∑ a ∈ observedSites (box N) (box (2^j)), ∑ b ∈ observedSites (box N) (box (2^j)),
        f (a.val,b.val) := by
  rw [Contact.window,Finset.sum_product,site_sum (box_in hN)]
  exact Finset.sum_congr rfl fun _ _ => site_sum (box_in hN) _

theorem terminal_bound (hN : 2^j ≤ N) (o : ↥(box N)) {X : Reading ↥(box N)}
    (hX : Measurable X) {f : Site × Site → ℝ≥0∞}
    (hf : ∀ a b : ↥(box N), f (a.val,b.val) ≤ ∫⁻ t, X (t 0) ∂Marked.law (graph N) 1 a b) :
    (∑ e ∈ Contact.window j, f e) ≤
      final (graph N) (ends j) [] (Adaptive.onPanel (chart o) (j+depth V)) X 1 := by
  rw [window_sum hN]
  erw [final_law (graph N) hX,ends,sum_weight]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← sum_weight]
  refine Finset.sum_le_sum fun b _ => mul_le_mul' ?_ (hf a b)
  simpa using end_panel o (Nat.le_add_right j (depth V)) b

theorem excess_law (o a b : ↥(box N)) (hk : k ≤ j) :
    ENNReal.ofReal (τ * Contact.clock ν j) *
      (∑ x ∈ observedSites (box N) (Contact.region V j),
        ∑' w, highWord ν V N j k τ (a.val,b.val) x.val w) ≤
      ∫⁻ t, crossing 1 (ball (chart o) (j+depth V) 4) (Relative.Probe.base 0 (j+depth V))
        (j-k) (5+(k+depth V)) 0 (t 0) ∂Marked.law (graph N) 1 a b := by
  let T := observedSites (box N) (Contact.region V j)
  let F (x : ↥(box N)) (t : History ↥(box N)) := excess ν V j k τ x (t 0)
  have hm (x : ↥(box N)) (_ : x ∈ T) : Measurable (F x) :=
    (measurable_excess _ _ _ _ _ _).comp (measurable_pi_apply 0)
  have he (x : ↥(box N)) : (∑' w, highWord ν V N j k τ (a.val,b.val) x.val w) =
      ∫⁻ t, F x t ∂Marked.law (graph N) 1 a b := by
    have h : a.val ∈ box N ∧ b.val ∈ box N ∧ x.val ∈ box N :=
      ⟨a.property,b.property,x.property⟩
    simp only [highWord,dite_eq_left h]
    exact Marked.law_total (graph N) 1 a b (measurable_excess ν V j k τ x)
  simp only [he]
  rw [← lintegral_finsetSum T hm,← lintegral_const_mul _ (Finset.measurable_sum T hm)]
  refine lintegral_mono_ae ?_
  filter_upwards [Marked.law_bound (graph N) a b (show (0 : ↥(box N) → ℝ) ≤ 1 from zero_le_one)]
    with t ht
  exact excess_crossing o ht.2 hk

theorem high_terminal (ν : Law) (V : Annulus) (τ : ℝ) (o : ↥(box N)) (hk : k ≤ j)
    (hr : (V.C+2)*2^j ≤ N) :
    ENNReal.ofReal (τ * Contact.clock ν j) * highMass ν V N j k τ ≤
      ENNReal.ofReal (Contact.unit ν j) *
        final (graph N) (ends j) [] (Adaptive.onPanel (chart o) (j+depth V))
          (crossing 1 (ball (chart o) (j+depth V) 4) (Relative.Probe.base 0 (j+depth V))
            (j-k) (5+(k+depth V)) 0) 1 := by
  have hN : 2^j ≤ N := (Nat.le_mul_of_pos_left _ (show 0 < V.C+2 by omega)).trans hr
  unfold highMass
  simp only [ENNReal.tsum_mul_left,← Finset.mul_sum]
  rw [mul_left_comm]
  apply mul_le_mul_right
  let f (x : Site) (e : Site × Site) := ∑' w, highWord ν V N j k τ e x w
  have h (x : Site) : (∑ e ∈ Scaling.Thermal.Length.ends (V.a/2) (V.A+V.a/2) j x, f x e) ≤
      ∑ e ∈ Contact.window j, f x e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => zero_le
  refine (mul_le_mul_right (Finset.sum_le_sum fun x _ => h x) _).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine terminal_bound (V := V) hN o (measurable_crossing ..) ?_
  intro a b
  rw [Contact.region,site_sum (box_in hr)]
  exact excess_law o a b hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
