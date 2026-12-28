module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Definition

/-! # Joining the two parity classes on the original lattice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open MeasureTheory Filter
open scoped Topology ComplexConjugate

private theorem repair_at (c : Table) (s t : ℤ) :
    repair c s t = repair (fun i j => c (s+i) (t+j)) 0 0 := by
  simp only [repair, difference, zero_add, add_zero, sub_eq_add_neg]

theorem d_eq (c : Table) (n j : ℤ) :
    d c n j = repair (fun s t => c (n+s+t) (j+s-t)) 0 0 := by
  rw [d, repair_at]
  congr 1
  funext s t
  unfold diagonal
  congr 1 <;> omega

theorem d_at (c : Table) {a : ℤ} (ha : a = 0 ∨ a = 1) (s t : ℤ) :
    d c (a+s+t) (s-t) = repair (diagonal c a) s t := by
  rw [d, show (a+s+t+(s-t))%2 = a by omega,
    show (a+s+t+(s-t))/2 = s by omega, show (a+s+t-(s-t))/2 = t by omega]

private def split : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p => (0+p.1+p.2,p.1-p.2)) (fun p => (1+p.1+p.2,p.1-p.2))
  invFun v := if (v.1+v.2)%2 = 0 then .inl ((v.1+v.2)/2,(v.1-v.2)/2)
    else .inr ((v.1+v.2)/2,(v.1-v.2)/2)
  left_inv := by
    rintro (⟨s,t⟩|⟨s,t⟩)
    all_goals dsimp only
    all_goals split_ifs <;> simp at * <;> omega
  right_inv := by
    rintro ⟨n,j⟩
    dsimp only
    split_ifs <;> simp only [Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq] <;> omega

variable {c : Table}

theorem d_summable (h₀ : Summable (Function.uncurry (repair (diagonal c 0))))
    (h₁ : Summable (Function.uncurry (repair (diagonal c 1)))) :
    Summable (Function.uncurry (d c)) := by
  apply split.summable_iff.mp
  refine Summable.sum _ ((h₀.congr (fun p => ?_))) (h₁.congr (fun p => ?_))
  · exact (d_at c (.inl rfl) p.1 p.2).symm
  · exact (d_at c (.inr rfl) p.1 p.2).symm

theorem norm_wave (i : ℤ) (p : ℝ) : ‖wave i p‖ = 1 := by
  simp [wave,Complex.norm_exp]

theorem wave_add (i j : ℤ) (p : ℝ) : wave (i+j) p = wave i p * wave j p := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_period (i : ℤ) (p : ℝ) : wave i (p+2*Real.pi) = wave i p := by
  unfold wave
  rw [show -(i:ℂ)*(↑(p + 2*Real.pi))*Complex.I =
      -(i:ℂ)*p*Complex.I + ((-i:ℤ):ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem phase (a s t : ℤ) (q p : ℝ) :
    wave (a+s+t) q * wave (s-t) p =
      wave a q * (wave s (q+p) * wave t (q-p+2*Real.pi)) := by
  rw [wave_period]
  unfold wave
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem summable_fourier (hc : Summable (Function.uncurry c)) (q p : ℝ) :
    Summable (fun x : ℤ × ℤ => (c x.1 x.2 : ℂ) * wave x.1 q * wave x.2 p) := by
  refine Summable.of_norm_bounded hc.norm fun x => ?_
  rw [norm_mul, norm_mul, norm_wave, norm_wave, Complex.norm_real, mul_one, mul_one]
  exact le_rfl

theorem fourier_d (h₀ : Summable (Function.uncurry (repair (diagonal c 0))))
    (h₁ : Summable (Function.uncurry (repair (diagonal c 1)))) (q p : ℝ) :
    fourier (d c) q p =
      fourier (repair (diagonal c 0)) (q+p) (q-p+2*Real.pi) +
      wave 1 q * fourier (repair (diagonal c 1)) (q+p) (q-p+2*Real.pi) := by
  let f := fun x : ℤ × ℤ => (d c x.1 x.2 : ℂ) * wave x.1 q * wave x.2 p
  have hs : Summable (f ∘ split) :=
    split.summable_iff.mpr (summable_fourier (d_summable h₀ h₁) q p)
  change ∑' i, f i = _
  rw [← split.tsum_eq f]
  change ∑' i, (f ∘ split) i = _
  rw [Summable.tsum_sum (hs.comp_injective Sum.inl_injective)
    (hs.comp_injective Sum.inr_injective)]
  have step (a : ℤ) (ha : a = 0 ∨ a = 1) :
      (∑' x : ℤ × ℤ, f (a+x.1+x.2,x.1-x.2)) =
        wave a q * fourier (repair (diagonal c a)) (q+p) (q-p+2*Real.pi) := by
    rw [fourier, ← tsum_mul_left]
    apply tsum_congr
    intro x
    simp only [f,d_at c ha]
    rw [mul_assoc,phase]
    ring
  exact congrArg₂ (· + ·) ((step 0 (.inl rfl)).trans (by simp [wave])) (step 1 (.inr rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
