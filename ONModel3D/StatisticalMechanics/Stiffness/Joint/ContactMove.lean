module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactForm
import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactDerivative
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Transport
import Mathlib.MeasureTheory.Function.L2Space

/-! The connected mean of two currents and distant fields does not change when both
currents are translated along a line without meeting the distant fields. By
clustering it tends to zero, so it vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped InnerProductSpace Topology

theorem continuous_integral_mul :
    Continuous fun p : RealTest × RealTest => ∫ y, p.1 y * p.2 y := by
  have h (f g : RealTest) : (∫ y, f y * g y) = ⟪g.toLp 2 volume, f.toLp 2 volume⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with y h1 h2
    rw [h1, h2]
    rfl
  simp only [h]
  exact (SchwartzMap.continuous_toLp.comp continuous_snd).inner
    (SchwartzMap.continuous_toLp.comp continuous_fst)

theorem dot_shift (x : Point 2) (u v : Fin 3 → RealTest) :
    dot (fun i => shiftProbe x (u i)) (fun i => shiftProbe x (v i)) = dot u v := by
  simp only [dot, shiftProbe_apply]
  exact Finset.sum_congr rfl fun i _ => integral_sub_right_eq_self (fun y => u i y * v i y) x

theorem shift_cur (x : Point 2) (u : Fin 3 → RealTest) :
    shift x (cur u) = cur fun i => shiftProbe x (u i) := by
  funext a
  cases a with
  | none => exact map_zero (SchwartzMap.compSubConstCLM ℝ x)
  | some i => rfl

theorem component_shift (x : Point 2) (j : Fin 3) (g : RealTest) :
    (Pi.single j (shiftProbe x g) : Fin 3 → RealTest) =
      fun i => shiftProbe x ((Pi.single j g : Fin 3 → RealTest) i) := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h, shiftProbe]

theorem curl_shift (x : Point 2) (i : Fin 3) (f : RealTest) :
    curl (Pi.single i (shiftProbe x f)) = fun k => shiftProbe x (curl (Pi.single i f) k) := by
  have h := (isSlot_curl i).shift x f
  rw [curlSlot_apply, curlSlot_apply, shift_cur] at h
  funext k
  exact congrFun h (some k)

namespace System

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m) {n : ℕ}

theorem continuous_component (i j : Fin 3) :
    Continuous fun f : RealTest => (Pi.single i f : Fin 3 → RealTest) j := by
  by_cases h : j = i
  · subst h
    simpa only [Pi.single_eq_same] using continuous_id'
  · simpa [h] using (continuous_const : Continuous fun _ : RealTest => (0 : RealTest))

theorem continuous_curlSlot (i : Fin 3) (a : Option (Fin 3)) :
    Continuous fun f : RealTest => curlSlot i f a := by
  cases a with
  | none => exact continuous_const
  | some k =>
    exact ((axisDerivative (k+1)).continuous.comp (continuous_component i (k+2))).sub
      ((axisDerivative (k+2)).continuous.comp (continuous_component i (k+1)))

theorem continuous_currentForm (w : 𝒜) (i j : Fin 3) :
    Continuous fun p : RealTest × RealTest => S.currentForm w i j p.1 p.2 := by
  simp only [currentForm_apply]
  refine Continuous.sub (continuous_iff_continuousAt.mpr fun p => ?_) (continuous_const.mul ?_)
  · refine Conv.mean (Conv.mul (Conv.mul (conv_field fun a => ?_) (conv_field fun a => ?_))
      (conv_const w))
    · exact ((continuous_curlSlot i a).comp continuous_fst).tendsto p
    · cases a with
      | none => exact tendsto_const_nhds
      | some k => exact ((continuous_component j k).comp continuous_snd).tendsto p
  · unfold dot
    refine continuous_finsetSum _ fun k _ => ?_
    exact continuous_integral_mul.comp
      (((continuous_curlSlot i (some k)).comp continuous_fst).prodMk
        ((continuous_component j k).comp continuous_snd))

/-- Clustering of the pair of currents. -/
theorem tendsto_currentForm {v : Fin n → Test} (hv : ∀ i, Compact (v i)) (i j : Fin 3)
    {f g : RealTest} (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    Tendsto (fun x => S.currentForm (∏ i, S.field (v i)) i j (shiftProbe x f) (shiftProbe x g))
      (cocompact (Point 2)) (𝓝 0) := by
  let u : Fin 2 → Test := ![cur (curl (Pi.single i f)), cur (Pi.single j g)]
  have hu : ∀ k, Compact (u k) := Fin.forall_fin_two.mpr
    ⟨compact_cur (compact_curl (compact_single i hf)), compact_cur (compact_single j hg)⟩
  have h := S.cluster v u hv hu
  simp only [Fin.prod_univ_two] at h
  change Tendsto (fun x => S.mean ((∏ i, S.field (v i)) *
    (S.field (shift x (cur (curl (Pi.single i f)))) * S.field (shift x (cur (Pi.single j g))))))
      _ (𝓝 (S.mean (∏ i, S.field (v i)) *
        S.mean (S.field (cur (curl (Pi.single i f))) * S.field (cur (Pi.single j g))))) at h
  rw [S.transverse _ _ (compact_single i hf) (compact_single j hg)] at h
  have h1 := h.sub_const (κ * S.mean (∏ i, S.field (v i)) *
    dot (curl (Pi.single i f)) (Pi.single j g))
  rw [mul_left_comm, ← mul_assoc, _root_.sub_self] at h1
  refine h1.congr fun x => ?_
  rw [currentForm_apply, curl_shift, component_shift, dot_shift, ← shift_cur, ← shift_cur,
    mul_comm (∏ i, S.field (v i))]

/-- Two currents on a line free of the other fields are uncorrelated with them. -/
theorem currentForm_zero {v : Fin n → Test} (hv : ∀ i, Compact (v i)) {U : Set (Point 2)}
    (hU : IsOpen U) (hd : ∀ i a, Disjoint U (tsupport (⇑(v i a)))) (i j : Fin 3)
    {f g : RealTest} (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    {z : Point 2} (hz : z ≠ 0)
    (hs : ∀ t : ℝ, tsupport (⇑(f.compSubConstCLM ℝ (t • z))) ⊆ U ∧
      tsupport (⇑(g.compSubConstCLM ℝ (t • z))) ⊆ U) :
    S.currentForm (∏ i, S.field (v i)) i j f g = 0 := by
  have hc (t : ℝ) {p : RealTest} (hp : HasCompactSupport (⇑p)) :
      HasCompactSupport (⇑(p.compSubConstCLM ℝ (t • z))) :=
    hp.comp_homeomorph (Homeomorph.subRight (t • z))
  have h1 := transport_pair (S.currentForm (∏ i, S.field (v i)) i j)
    (S.continuous_currentForm _ i j) z f g fun t a =>
      (S.isPairForm hv hU hd).derivative i j a (hc t hf) (hc t hg) (hs t).1 (hs t).2
  have ht : Tendsto (fun t : ℝ => t • z) atTop (cocompact (Point 2)) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_smul]
    exact tendsto_norm_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hz)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (h1 t).symm)
    ((S.tendsto_currentForm hv i j hf hg).comp ht)

end System

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
