module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Scale.Basic

/-! The magnetic response inside a box, including its corners. Each
displacement is reflected into the box with multiplicity at most eight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℕ} {x : Site}

private def reflect (b : Fin 3 → Bool) (d : Site) : Site :=
  fun i => if b i then -d i else d i

private theorem twoPoint_reflect (hν : IsFreeBoundaryState β ν)
    (b : Fin 3 → Bool) (d : Site) : twoPoint ν (reflect b d) = twoPoint ν d := by
  have he (v : Site) : twoPoint ν (fun i => |v i|) = twoPoint ν v := by
    simpa only [harmonic_one] using harmonic_abs Threshold.beta_pos.le hν (.inl rfl) v
  have hh : (fun i => |reflect b d i|) = (fun i => |d i|) := by
    funext i
    unfold reflect
    split <;> simp
  exact (he _).symm.trans ((congrArg (twoPoint ν) hh).trans (he d))

private theorem inward (hx : x ∈ box R) (d : Site) (hd : d ∈ box R) :
    ∃ b : Fin 3 → Bool, x + reflect b d ∈ box R := by
  choose b hb using show ∀ i : Fin 3, ∃ t : Bool,
      x i + (if t then -d i else d i) ∈ Finset.Icc (-(R:ℤ)) R from by
    intro i
    have ha := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    have hz := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd i)
    by_cases h : -(R:ℤ) ≤ x i + d i ∧ x i + d i ≤ R
    · exact ⟨false,Finset.mem_Icc.mpr h⟩
    · exact ⟨true,Finset.mem_Icc.mpr (by simp only [ite_true]; omega)⟩
  exact ⟨b,Fintype.mem_piFinset.mpr hb⟩

theorem row_lower (hν : IsFreeBoundaryState β ν) (hx : x ∈ box R) :
    boxSum ν R ≤ 8 * row ν R x := by
  classical
  choose! b hb using inward hx
  let f (d : Site) := (b d,x + reflect (b d) d)
  let g (a : (Fin 3 → Bool) × Site) := twoPoint ν (a.2-x)
  have hi : Function.Injective f := by
    intro u v he
    have he₁ : b u = b v := congrArg Prod.fst he
    have he₂ : x + reflect (b u) u = x + reflect (b v) v := congrArg Prod.snd he
    rw [he₁] at he₂
    have hh := add_left_cancel he₂
    funext i
    have h := congrFun hh i
    by_cases ht : b v i <;> simpa [reflect,ht] using h
  have hs : (box R).image f ⊆ (Finset.univ : Finset (Fin 3 → Bool)) ×ˢ box R := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,hb d hd⟩
  calc
    _ = ∑ a ∈ (box R).image f, g a := by
      rw [Finset.sum_image hi.injOn]
      simp only [g,f,add_sub_cancel_left,twoPoint_reflect hν,boxSum]
    _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin 3 → Bool)) ×ˢ box R, g a :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Threshold.twoPoint_nonneg hν _)
    _ = _ := by
      rw [Finset.sum_product]
      simp [g,row,Finset.sum_const,nsmul_eq_mul]

theorem rows (hν : IsFreeBoundaryState β ν) (R : ℕ) :
    (∑ x ∈ box R, row ν R x) = variance ν R := (variance_eq_sum hν R).symm

theorem variance_upper (hν : IsFreeBoundaryState β ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R →
      variance ν R ≤ C * (box R).card * boxSum ν R := by
  obtain ⟨C,hC,h⟩ := Dipole.magnetic_sum hν
  refine ⟨C,hC,fun R hR => ?_⟩
  rw [← rows hν]
  have hr (x : Site) : row ν R x ≤ C * boxSum ν R := by
    have hx := h R hR x 0
    simp only [zero_add] at hx
    refine le_trans (le_of_eq ?_) hx
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_sub x i]
    exact spinTwoPoint_neg (Threshold.state_of_free hν).stationary _
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hr i)).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower
end
