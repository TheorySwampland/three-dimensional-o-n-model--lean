module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Support
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone.Drop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Preserve the weak endpoint price with an enlarged axial unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak

open MeasureTheory NonGaussian
open NonGaussian.Relative
open NonGaussian.Relative.Weak (State)
open NonGaussian.Encounter NonGaussian.NearLeg NonGaussian.Threshold
open NonGaussian.Dipole.Label (Far)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J : State}
  {A Z : Finset Site} {δ ε : ℝ}
open NonGaussian.Relative.Weak (Spaced Offset Full Receiver small overhead price)
open NearLeg.Mirror (magnetic local_upper)
open NonGaussian.Qualification (amplitude amplitude_pos)

variable {X Y : List Site} {f : Site → Site} {t w x : Site} {D m r : ℕ} {C a V H : ℝ}

theorem Strong.receiver (h : Strong ν J A δ) (hν : IsFreeBoundaryState betaChi ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hx : ∀ z ∈ X, z ∈ A) (hf : ∀ z ∈ X, f z ∈ A)
    (ho : ∀ x ∈ X, Offset r x (f x)) (ha : 0 ≤ a)
    (hv : 72 * amplitude ν (r/4) ≤ V) (hh : 0 ≤ H)
    (hw : ∀ z ∈ X, a * J.pair z w ≤ H)
    (hw' : ∀ x ∈ X, ∀ z ∈ X, a * J.visit x w (f z) ≤ V * H)
    (hδ : Safe ν m r V δ) : Receiver J f X w a (axial ν r + δ) V H := by
  have hp (z) (hz : z ∈ X) := List.mem_append_left Y hz
  have hA := amplitude_pos hν (r/4)
  have hV : 0 ≤ V := by linarith only [hv,hA]
  refine ⟨ha,add_pos_of_pos_of_nonneg (axial_pos hν r) hδ.nonneg,hV,hh,?_,?_,hw,hw'⟩
  · intro z hz y hy
    exact (h.pair z (hx z hz) _ (hf y hy)).trans
      (add_le_add (magnetic hν (s.inward (hp _ hy) (hp _ hz) (ho _ hy)).symm) le_rfl)
  intro x h₁ y h₂ z h₃
  have he := local_upper hν (s.inward (hp _ h₂) (hp _ h₁) (ho _ h₂))
    (s.inward (hp _ h₃) (hp _ h₁) (ho _ h₃))
  refine (h.visit _ (hx x h₁) _ (hf y h₂) _ (hf z h₃)).trans
    ((add_le_add he hδ.visit).trans ?_)
  have hn : 8*amplitude ν (r/4) ≤ V/2 := by linarith only [hv,hA]
  linarith only [mul_le_mul_of_nonneg_right hn (axial_nonneg hν r),mul_nonneg hV hδ.nonneg]

private theorem pay {p : ℕ} (hC : 1 ≤ C) (hv : 0 ≤ V) (hU : 0 ≤ H)
    (hd : 0 ≤ δ) (hs : δ ≤ V^p * H) :
    C * V^p * H + δ ≤ 2*C * V^p * (H + δ) := by
  have hp := zero_le_one.trans hC
  linarith only [hs,mul_le_mul_of_nonneg_right hC
    (by positivity : 0 ≤ V^p * H), show 0 ≤ C * V^p * δ by positivity]

theorem Interior.weak (h : Interior ν J A δ) (hν : IsFreeBoundaryState betaChi ν)
    (s : Spaced (X++Y) t (D*r) r)
    (hm : X.length+Y.length = m) (hb : X.length = Y.length+1)
    (hx : ∀ z ∈ X++Y, z ∈ A) (ht : t ∈ A) (hf : ∀ z ∈ X, f z ∈ A)
    (ho : ∀ x ∈ X, Offset r x (f x)) (hd : axial ν (D*r) ≤ small m * axial ν r)
    (hg : Full ν m D C) (hc : 1 ≤ C) (ha : 0 ≤ a)
    (hv : 72 * amplitude ν (r/4) ≤ V) (hh : 0 ≤ H)
    (hw : ∀ z ∈ X, a * J.pair z w ≤ H)
    (hw' : ∀ x ∈ X, ∀ z ∈ X, a * J.visit x w (f z) ≤ V * H)
    (hδ : Safe ν m r V δ) :
    a * J.read (Relative.Weak.source X Y w t) ≤ overhead m * (2*C) * V^m * H := by
  have hs (z) (hz : z ∈ X) := hx z (List.mem_append_left _ hz)
  have hr := h.toStrong.receiver hν s hs hf ho ha hv hh hw hw' hδ
  have hn : ((X.length+Y.length : ℕ):ℝ) ≤ δ⁻¹ := hm.symm ▸ hδ.length
  have hu := axial_nonneg hν r
  refine price hr (by linarith only [hc]) (by omega) (by omega)
    (h.support hν s (by omega) hs hf ho hd hδ) (fun z hz => ?_) (fun z hz => ?_)
  · exact (h.source X Y hn hx _ (hs z hz) _ ht).trans
      ((add_le_add (hg.center hν s hm hb hv hz) le_rfl).trans
        (pay hc hr.double hu hδ.nonneg hδ.center))
  exact (h.source X Y hn hx _ (hf z hz) _ ht).trans
    ((add_le_add (hg.auxiliary hν s hm hb hv hz (ho _ hz)) le_rfl).trans
      (pay hc hr.double hu hδ.nonneg hδ.auxiliary))

/-- Strictness at one bond follows from decay and monotonicity of
the axial differences. -/
theorem axial_strict (hν : IsFreeBoundaryState betaChi ν) : axial ν 1 < 1 := by
  have h₀ : axial ν 0 ≤ 1 := (le_abs_self _).trans
    (StatisticalMechanics.PhaseDiagram.abs_spinTwoPoint_le_one ν _)
  by_contra! hh
  have hb (n : ℕ) : axial ν 1 ≤ axial ν n := by
    induction n with
    | zero => exact axial_antitone hν (by decide)
    | succ n ih =>
      have he := Cone.axial_drop_antitone hν (Nat.zero_le n)
      change axial ν n - axial ν (n+1) ≤ axial ν 0 - axial ν 1 at he
      linarith only [ih,he,h₀,hh]
  have ht := ge_of_tendsto' (Qualification.axial_tendsto_zero hν) hb
  exact (axial_pos hν 1).not_ge ht

theorem Strong.pair_one (h : Strong ν J A δ) (hν : IsFreeBoundaryState betaChi ν)
    (hd : δ ≤ 1 - axial ν 1) (hx : x ∈ A) (ht : t ∈ A) : J.pair x t ≤ 1 := by
  by_cases he : x = t
  · rw [he,State.pair,div_self',J.one]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hz : 1 ≤ ((x-t) i).natAbs := by rw [Pi.sub_apply]; omega
  have hh := (twoPoint_le_axial hν (x-t) i).trans (axial_antitone hν hz)
  exact (h.pair x hx t ht).trans ((add_le_add hh hd).trans_eq (by ring))

variable {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}

theorem restrict_flow (g : Flow F μ J A w a) (hz : Z ⊆ A) : Flow F μ J Z w a :=
  ⟨g.radius,fun t ht => g.total t (hz ht),fun x hx t ht => g.first x (hz hx) t (hz ht),
    fun t ht _ hm x hx => g.odd t (hz ht) hm x (fun i => hz (hx i))⟩

theorem single (g : Flow F μ J A w a) (hν : IsFreeBoundaryState betaChi ν)
    (h : Strong ν J A δ) (hd : δ ≤ 1 - axial ν 1)
    (hx : x ∈ A) (ht : t ∈ A) : (∫ s, F.w x s ∂μ t) ≤ incoming μ x := by
  rw [g.first _ hx _ ht,g.total _ hx]
  have hv := h.pair_one hν hd hx ht
  have hu := (visit_product J x w t).trans
    (mul_le_of_le_one_right (mul_nonneg zero_le_two (show 0 ≤ J.pair x w from J.nonneg _)) hv)
  linarith only [mul_le_mul_of_nonneg_left hu g.radius]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak
