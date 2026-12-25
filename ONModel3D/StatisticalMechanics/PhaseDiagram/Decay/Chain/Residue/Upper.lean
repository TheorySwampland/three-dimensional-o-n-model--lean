module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Rigid

/-! The two-point function of the double labels is at most `4 α ^ 2 / |x| ^ 2`, by the
inequality of star.md with one mark and `Rigid`, decay-vanish.md, 四.11. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p q : Space}

/-- Different points are apart at a small scale. -/
theorem exists_apart (hpq : p ≠ q) : ∃ r : ℝ, 0 < r ∧ Apart r p q := by
  obtain ⟨r,hr,h⟩ := exists_lower (fun a : Fin 3 => |p a - q a|) (fun a => p a ≠ q a)
    fun a ha => abs_pos.mpr (sub_ne_zero.mpr ha)
  refine ⟨r / 8,by positivity,hpq,fun a => ?_⟩
  by_cases ha : p a = q a
  · exact .inl ha
  · right
    linarith [h a ha]

theorem double_upper (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hpq : p ≠ q) {η : ℝ} (hη : 0 < η) : ∀ᶠ R in atTop,
      read i j ν [.pole true p,.pole false q] R ≤ 4 * coefficient i j ν R ^ 2 * (‖p - q‖⁻¹) ^ 2 + η := by
  obtain ⟨r,hr,hap⟩ := exists_apart hpq
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  have hB : 0 < B := by
    obtain ⟨R,h3,h4⟩ := hp.exists
    linarith
  obtain ⟨L,hL⟩ := exists_nat_gt (‖p‖ + ‖q‖ + r)
  have hd : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  obtain ⟨a,ha⟩ := hap.exists_axis
  have hne : p a ≠ q a := fun e => by
    rw [e,sub_self,abs_zero] at ha
    linarith
  have hε : (0:ℝ) < r / 2 := by positivity
  have h1 := rigid h hij hf p q r (r / 2) L hε (by linarith) hap (by linarith [norm_nonneg q])
    (by linarith [norm_nonneg p])
  have h2 := hf.star h hij 1 p (fun _ => q) (fun _ => 1) r (r / 2) L hε (by linarith)
    ⟨fun _ => hap,fun k l hkl => absurd (Subsingleton.elim k l) hkl,⟨a,fun _ => hne⟩,
      fun k => ⟨a,hne.symm,fun l hl => absurd (Subsingleton.elim l k) hl⟩⟩ (by linarith [norm_nonneg q])
    (fun _ => by linarith [norm_nonneg p]) (η / (2 * B)) (by positivity)
  filter_upwards [h2,h1.eventually_le_const (by positivity : (0:ℝ) < η * ‖p - q‖ / 8),hp]
    with R g1 g3 g4
  have hα := hA.trans_le g4.1
  simp only [star,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton,lt_irrefl,ite_false,
    zero_div,add_zero,one_mul,one_pow] at g1
  set α := coefficient i j ν R
  set l := read i j ν (taken true L (r / 2) p ++ taken false L (r / 2) q) R
  set K := read i j ν [.pole true p,.pole false q] R
  set d := ‖p - q‖⁻¹
  have hd' : 0 < d := inv_pos.mpr hd
  have k1 : l ≤ 4 * α ^ 2 * d + η * ‖p - q‖ / 8 := by linarith
  have k2 : 2 / α * d * l ≤ 8 * α * d ^ 2 + η / (4 * α) := by
    calc _ ≤ 2 / α * d * (4 * α ^ 2 * d + η * ‖p - q‖ / 8) := by gcongr
      _ = _ := by
          simp only [d]
          field_simp
          ring
  have k3 : K / α ≤ 4 * α * d ^ 2 + η / (4 * α) + η / (2 * B) := by linarith
  rw [div_le_iff₀ hα] at k3
  have k4 : (4 * α * d ^ 2 + η / (4 * α) + η / (2 * B)) * α = 4 * α ^ 2 * d ^ 2 + η / 4 + η / (2 * B) * α := by
    field_simp
  have k5 : η / (2 * B) * α ≤ η / 2 := by
    calc _ ≤ η / (2 * B) * B := by gcongr; exact g4.2
      _ = _ := by field_simp
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
