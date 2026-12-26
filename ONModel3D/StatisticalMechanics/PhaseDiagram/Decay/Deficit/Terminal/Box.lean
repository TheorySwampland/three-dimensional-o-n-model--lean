module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Screen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Cell

/-! Layer sums for the box of complete cells. The radius of the difference box is
four times the recording radius, so the outer part uses monotonicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory Finset Screen Growth
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

variable {N : ℕ+} {β η : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {p : ℤ} {R : ℕ}

theorem charge_box (h : Setting β ν i j) (hη : 0 < η) (C₀ : ℝ) :
    ∃ A > 0, Late i j ν η C₀ fun R => 1 ≤ R ∧
      charge i j 2 ν 0 ≤ A * double i j ν R ^ 2 * ((4 * R : ℕ) : ℝ) ^ (2 + 2 * η) ∧
        ∀ z : Site, 1 ≤ radius z → radius z ≤ 4 * R → charge i j 2 ν z ≤
          A * double i j ν R ^ 2 * (((4 * R : ℕ) : ℝ) / radius z) ^ (2 + 2 * η) := by
  obtain ⟨A,hA,R₀,hc⟩ := charge_record h hη C₀
  refine ⟨max A 1,by positivity,R₀,fun R hR hrec => ?_⟩
  obtain ⟨hr,h₀,hz⟩ := hc R hR hrec
  have h₂ : 2*R ≤ 4*R := by omega
  have ha := le_max_left A 1
  refine ⟨hr,h₀.trans (by gcongr),fun z h₁ h₄ => ?_⟩
  rcases le_or_gt (radius z) (2*R) with he | he
  · exact (hz z h₁ he).trans (by gcongr)
  have hb := charge_le_axis h.state h.ne two_ne_zero z
  rw [← double_sq h.state h.ne] at hb
  have hp := profile h.state h.ne
  refine hb.trans ((pow_le_pow_left₀ (hp.double_pos _).le (hp.double_anti (by omega : R ≤ radius z)) 2).trans ?_)
  have hm := le_max_right A 1
  refine (le_mul_of_one_le_left (sq_nonneg _) hm).trans (le_mul_of_one_le_right (by positivity) ?_)
  exact Real.one_le_rpow ((one_le_div (Nat.cast_pos.mpr h₁)).mpr (Nat.cast_le.mpr h₄)) (by positivity)

theorem diff_box {x y : Site} (hx : x ∈ front₀ p 0 R R) (hy : y ∈ front₀ p 0 R R) :
    y - x ∈ box (4*R) := by
  rw [← radius_le,radius_le_iff]
  intro k
  have h₁ := mem_front₀.mp hx
  have h₂ := mem_front₀.mp hy
  simp only [abs_le] at h₁ h₂
  rw [Pi.sub_apply]
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl|rfl|rfl <;> omega

theorem layer_box (h : Setting β ν i j) (hη : 0 < η) (hη' : η ≤ 1/20) (C₀ : ℝ) :
    ∃ C > 0, Late i j ν η C₀ fun R => ∀ v : ℝ, 1/R ≤ v → v ≤ 1 →
      ∀ p : ℤ, ∀ x ∈ front₀ p 0 R R,
        ∑ y ∈ front₀ p 0 R R with |(y 0 : ℝ) - x 0| ≤ v * R,
          link ν.toMeasure (amp i j x) (amp i j y) ≤ C * unit i j ν R * v ^ (1 - 2 * η) := by
  obtain ⟨A,hA,R₀,hc⟩ := charge_box h hη C₀
  obtain ⟨B,hB,hb⟩ := Face.layer_sum hη hη'
  refine ⟨B * A * 4 ^ (2+2*η),by positivity,R₀,fun R hR hrec v hv _ p x hx => ?_⟩
  obtain ⟨hr,h₀,hz⟩ := hc R hR hrec
  have hr' : (0:ℝ) < R := Nat.cast_pos.mpr hr
  have hv' : 0 < v := (by positivity : (0:ℝ) < 1/R).trans_le hv
  have hm : 1 ≤ ⌊v * R⌋₊ := (Nat.one_le_floor_iff _).mpr ((div_le_iff₀ hr').mp hv)
  have hn : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  have hq : ((N:ℝ)-2) / (2*N) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hp := profile h.state h.ne
  have ht := hb (charge i j 2 ν) (A*double i j ν R^2) (4*R) _ (by positivity)
    (by omega) hm h₀ hz hp.double_charge_nonneg
  simp only [Source.link_amp h.state h.ne,← Finset.mul_sum]
  refine (mul_le_of_le_one_left (sum_nonneg fun z _ => hp.double_charge_nonneg _) hq).trans ?_
  rw [← sum_image (g := fun y => y-x) (f := charge i j 2 ν)
    (fun _ _ _ _ he => sub_left_injective he)]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun z _ _ => hp.double_charge_nonneg z)) (ht.trans ?_)
  · intro z hmem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hmem
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨diff_box hx hy,Nat.le_floor ?_⟩
    rw [Nat.cast_natAbs,Int.cast_abs,Pi.sub_apply,Int.cast_sub]
    exact hy'
  calc _ ≤ B * (A * double i j ν R ^ 2) * ((4*R:ℕ):ℝ)^(2+2*η) * (v*R)^(1-2*η) := by
           gcongr
           · linarith
           · exact Nat.floor_le (by positivity)
    _ = B * A * 4 ^ (2+2*η) * ((R:ℝ)^(2+2*η) * (R:ℝ)^(1-2*η) * double i j ν R ^ 2) *
          v^(1-2*η) := by
        rw [Nat.cast_mul,Real.mul_rpow (by positivity) hr'.le,Real.mul_rpow hv'.le hr'.le]
        push_cast
        ring
    _ = _ := by rw [← Real.rpow_add hr',show 2+2*η + (1-2*η) = ((3:ℕ):ℝ) by push_cast; ring,
                  Real.rpow_natCast,unit]

theorem form_box (h : Setting β ν i j) (hη : 0 < η) (hη' : η ≤ 1/20) (C₀ : ℝ) :
    ∃ C > 0, Late i j ν η C₀ fun R => 1 ≤ R ∧ 4 ≤ unit i j ν R ∧
      ∀ (p : ℤ) (S : Finset Site), S ⊆ front₀ p 0 R R → ∀ r : ℝ, 1/R ≤ r → r ≤ 1 → ∀ v : ↥S → ℝ,
        (∀ x y, v x ≠ 0 → v y ≠ 0 → |(y.val 0 : ℝ) - x.val 0| ≤ r * R) →
          form ν i j _ v ≤ C * unit i j ν R * r^(1-2*η) * ∑ x, v x^2 := by
  classical
  obtain ⟨C,hC,R₀,hc⟩ := layer_box h hη hη' C₀
  obtain ⟨R₁,hu⟩ := late_unit h hη hη' C₀
  refine ⟨C,hC,max R₀ R₁,fun R hR hrec => ?_⟩
  obtain ⟨h₁,h₂⟩ := hu R (le_of_max_le_right hR) hrec
  refine ⟨h₁,h₂,fun p S hS r hr hr' v hv => form_le h fun x hx => ?_⟩
  refine le_trans ?_ (hc R (le_of_max_le_left hR) hrec r hr hr' p x.val (hS x.2))
  refine sum_support_le hS (f := fun y => link ν.toMeasure (amp i j x.val) (amp i j y))
    (fun y => ?_) fun y hy => hv _ _ hx hy
  exact link_signal_nonneg h (S := {x.val,y}) ⟨x.val,by simp⟩ ⟨y,by simp⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
