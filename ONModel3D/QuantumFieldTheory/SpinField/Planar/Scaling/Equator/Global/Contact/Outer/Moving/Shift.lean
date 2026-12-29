module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pass
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Tactic.FieldSimp

/-! Moving a resolvent to the right costs a short interval and the change of the scalar reference. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Moving

open MeasureTheory Set

open Filter UniqueCFT.Entropy.Kosaki
open scoped Topology

theorem shift {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun t => f (t+a)) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi 0, f t) = (∫ t in Ioc 0 a, f t) + ∫ t in Ioi (0:ℝ), f (t+a) := by
  have hd (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun y => y+a) 1 (Ioi 0) x :=
    ((hasDerivAt_id' x).add_const a).hasDerivWithinAt
  have hi : InjOn (fun y => y+a) (Ioi (0:ℝ)) := fun _ _ _ _ h => add_right_cancel h
  have hr := hf.mono_set (Ioi_subset_Ioi ha.le)
  have hu := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi f
  have hv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi f
  simp only [image_add_const_Ioi,zero_add,abs_one,one_smul] at hu hv
  refine ⟨hu.mp hr,?_⟩
  have hdis : Disjoint (Ioc 0 a) (Ioi a) :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy
  have ht := setIntegral_union hdis measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self) hr
  rw [Ioc_union_Ioi_eq_Ioi ha.le,hv] at ht
  exact ht

theorem narrow {d : ℝ → ℝ} {ε : ℝ} (hd : IntegrableOn d (Ioi 0)) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧
      (∫ t in Ioc 0 a, d t) + a * (∫ t in Ioi 0, envelope 1 t) < ε := by
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hanti : Antitone (fun n => Ioc 0 (r n)) := by
    intro i j hij
    exact Ioc_subset_Ioc_right (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hs : (⋂ n : ℕ, Ioc 0 (r n)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    have hx' := mem_iInter.mp hx
    obtain ⟨n,hn⟩ := (ht.eventually_lt_const (hx' 0).1).exists
    exact not_le.mpr hn (hx' n).2
  have hlim := tendsto_setIntegral_of_antitone (fun _ => measurableSet_Ioc) hanti
    ⟨0,hd.mono_set Ioc_subset_Ioi_self⟩
  rw [hs,setIntegral_empty] at hlim
  have hsum := hlim.add (ht.mul_const (∫ t in Ioi 0, envelope 1 t))
  rw [zero_mul,zero_add] at hsum
  obtain ⟨n,hn⟩ := (hsum.eventually_lt_const hε).exists
  exact ⟨r n,hp n,hn⟩

theorem baseline {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    1/(1+t)-1/(1+(t+a)) ≤ a * envelope 1 t := by
  have he : 1/(1+t)-1/(1+(t+a)) = a/((1+t)*(1+(t+a))) := by
    field_simp
    ring
  rw [he,envelope]
  split
  · rw [mul_one,div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right ha.le (by nlinarith)
  · rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Moving
end
