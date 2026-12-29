module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Chain.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Gram

/-! Realize the point insertion on the same reflected chart as
the magnetic field. The positive change of field unit is paid once
per letter, including on both halves of the reflected word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Critical Critical.Rotation QFTInfra.Foundation Filter MeasureTheory
open FirstZero.Ball (RealWord)
open Equator.Magnetic (kernel)
open scoped InnerProductSpace

variable {M : MomentFamily 2} {K : Rotation.Kernel 2} {Q : FieldLaw 2} {c t R : ℝ}

theorem empty (Q : FieldLaw 2) (a : Fin 0 → Fin 2) (x : Config 2 0) :
    kernel Q 0 a x = 1 := by
  have hi : Function.Injective x := fun i => i.elim0
  simp only [Equator.Magnetic.kernel, ite_eq_left hi]
  apply Tendsto.limUnder_eq
  simpa only [RealWord,mixedMoment,Fin.prod_univ_zero,integral_const,probReal_univ,one_smul]
    using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))

theorem realize (hr : JointMirrors M) (hd : ChartDensity M K) (hc : 0 < c)
    (hK : ∀ n (l : Fin n → Fin 2) (X : Config 2 n), X ∈ chart n →
      kernel Q n l X = c ^ n * K n l X)
    (ht : 0 < t) (hR : 0 < R)
    (hb : ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n),
      (∀ a b, a ≠ b → t ≤ |x a 0 - x b 0|) → |kernel Q n l x| ≤ R^n) :
    let h := hr.axis 0
    ∃ (V : PointFamily h K) (A : Fin 2 → h.gram.Space →L[ℂ] h.gram.Space),
      (∀ j, ‖A j‖ ≤ R/c) ∧ ∀ (j : Fin 2) (n : ℕ) (l : Fin n → Fin 2)
        (x : Config 2 n), Spaced 0 t x →
        A j (V.vector n l x) = V.vector (n+1) (Fin.cons j l) (prepend 0 t x) := by
  let h := hr.axis 0
  have h₀ (a : Fin 0 → Fin 2) (x : Config 2 0) : K 0 a x = 1 := by
    have he := hK 0 a x ⟨0,(positive_nil 0 x).2⟩
    rwa [empty,pow_zero,one_mul,eq_comm] at he
  have hΩ : ‖point h (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0‖ = 1 := by
    have hg := hd.point_gram h (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0
      (positive_nil 0 Fin.elim0) (positive_nil 0 Fin.elim0)
    erw [h₀,Complex.ofReal_one] at hg
    have hs := (inner_self_eq_norm_sq (𝕜 := ℂ)
      (point h (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0)).symm.trans (congrArg Complex.re hg)
    rw [Complex.one_re] at hs
    nlinarith [norm_nonneg (point h (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0)]
  let V : PointFamily h K := {
    vector := fun _ => point h
    gram := fun a b _ _ hx hy => hd.point_gram h a b hx hy
    translate := fun a _ hx => hd.point_translate h a hx
    vacuum_norm := hΩ }
  refine ⟨V,operators V hd ht (div_pos hR hc) ?_⟩
  intro n l x hx
  have hi : x ∈ chart n := by
    refine ⟨0,fun i j he => ?_⟩
    by_contra hne
    have hh := ht.trans_le (hx i j hne)
    simp [show x i 0 = x j 0 from he] at hh
  have hh := hb n l x hx
  rw [hK _ _ _ hi,abs_mul,abs_of_pos (pow_pos hc _)] at hh
  rw [div_pow,le_div_iff₀' (pow_pos hc _)]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
