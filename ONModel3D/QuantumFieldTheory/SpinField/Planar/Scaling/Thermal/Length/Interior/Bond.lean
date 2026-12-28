module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Row
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gap

/-! On the first few scales there may be no room for a reflected
enlargement. A single directed current supplies a positive bond
bound on the entire temperature band, independently of the volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open NonGaussian (betaChi)

variable {I E : Type} [Fintype I] [Fintype E] {J : E → ℝ} {a : ℝ}

theorem bond (χ : E → Charge I) (hJ : ∀ i, 0 ≤ J i)
    (e : E) (ha : 0 < a) (he : a ≤ J e) :
    a / 2 / Real.exp a ≤ fourier χ J (χ e) := by
  classical
  let A : E → ℝ := Pi.single e a
  have hp (i : E) : 0 ≤ A i := by
    by_cases hi : i = e
    · subst i; simpa [A] using ha.le
    · simp [A,Pi.single_eq_of_ne hi]
  have hA (i : E) : A i ≤ J i := by
    by_cases hi : i = e
    · subst i; simpa [A] using he
    · simpa [A,Pi.single_eq_of_ne hi] using hJ i
  have hv : partition χ A 1 ≤ Real.exp a := by
    have h := partition_le_exp χ A hp 1 (t := 1) ⟨zero_le_one,le_rfl⟩
    simpa [A,partition,decrease,angleWeight] using h
  let u : XY.Current.Arrow E := (e,false)
  let m : XY.Current.Arrow E → ℕ := Pi.single u 1
  have hm : χ e * XY.Current.monomial (XY.Current.direction χ) m = 1 := by
    unfold m
    rw [XY.Current.monomial_single,pow_one]
    exact mul_inv_cancel _
  have hw : XY.Current.weight (XY.Current.rate A) m = a / 2 := by
    rw [XY.Current.weight,Finset.prod_eq_single_of_mem u (Finset.mem_univ u)]
    · simp [m,u,XY.Current.rate,A]
    · intro i _ hi
      simp [m,Pi.single_eq_of_ne hi]
  have hs := le_hasSum (XY.Current.hasSum_coefficient χ A (χ e)) m
    (fun n _ => XY.Current.sector_nonneg _ (XY.Current.rate_nonneg hp) _ n)
  rw [XY.Current.sector,ite_eq_left hm,hw] at hs
  refine le_trans (b := fourier χ A (χ e)) ?_ ?_
  · exact (div_le_div_of_nonneg_left (half_pos ha).le (partition_pos _ _ _) hv).trans
      (div_le_div_of_nonneg_right hs (partition_pos _ _ _).le)
  rw [fourier_eq,fourier_eq]
  exact comparison _ hp hA _ _ _

theorem multiply (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} {x y z : I}
    (hx : q x = 1) (hy : q y = 1) (hz : q z = 1) :
    response G q x y ^ 2 * response G q y z ^ 2 ≤ response G q x z := by
  have h := fourier_pair_le G.charge (G.weaken_nonneg q) (evaluation x / evaluation y)
    (evaluation y / evaluation z)
  rw [div_mul_div_cancel] at h
  simp only [response,hx,hy,hz,Real.sqrt_one,one_mul]
  exact h.trans (mul_le_of_le_one_right (fourier_nonneg _ (G.weaken_nonneg q) _)
    (XY.Current.fourier_le_one ..))

variable {β : ℝ} {Λ : Finset Site} {q : ↥Λ → ℝ} {x y : ↥Λ}

theorem step (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hx : q x = 1) (hy : q y = 1) (i : Fin 3) (hxy : y.val = x.val + Pi.single i 1) :
    betaChi / 2 / 2 / Real.exp (betaChi / 2) ≤
      response (freeGraph (in_band hb).1.le Λ) q x y := by
  let G := freeGraph (in_band hb).1.le Λ
  let e : ↥(XY.Current.internalBonds Λ) :=
    ⟨(x.val,i),XY.Current.mem_internal.mpr ⟨x.property,by
      change x.val + Pi.single i 1 ∈ Λ
      rw [← hxy]
      exact y.property⟩⟩
  have hr : G.right e = y := Subtype.ext hxy.symm
  have hl : G.left e = x := rfl
  have he : G.charge e = evaluation x / evaluation y := by rw [Graph.charge,hl,hr]
  have hj : betaChi / 2 ≤ G.weaken q e := by
    rw [Graph.weaken,hl,hr,hx,hy,Real.sqrt_one,mul_one,mul_one]
    exact hb.1
  rw [response,hx,hy,Real.sqrt_one,one_mul,one_mul,← he]
  exact bond G.charge (G.weaken_nonneg q) e (half_pos NonGaussian.Threshold.betaChi_pos) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior
