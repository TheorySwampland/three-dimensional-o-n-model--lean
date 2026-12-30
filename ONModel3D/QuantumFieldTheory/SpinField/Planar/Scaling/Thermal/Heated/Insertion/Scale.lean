module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Order

/-! The inserted covariance read on another mesh. The temperature and the
lattice sites are kept, so the dose, the positions and the units change by
the ratios of the two scales. A word with a nonzero charge gives zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (position)
open Reheat.Reconstruction (ends)
open Heat.Sign (charge)
open Detect (Row)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ} {t : ℝ} {P Q : FieldLaw 2}
    {k n : ℕ}

theorem cell_position (a : Spacing) (x : Site) : Collision.cell a (position a x) = x := by
  funext i
  simp only [Collision.cell,position]
  rw [mul_div_cancel_left₀ _ a.property.ne',Int.floor_intCast]

theorem charge_reindex {m : ℕ} (e : Fin m ≃ Fin n) (s : Fin n → Bool) (x : Fin n → Site) :
    charge (s ∘ e) (x ∘ e) = charge s x := by
  unfold charge
  exact Fintype.prod_equiv e _ _ fun _ => rfl

private theorem append_balanced (b : Bool) (s : Fin n → Bool)
    (h : Reheat.Reconstruction.Balanced (Heat.Sign.append b s)) :
    Reheat.Reconstruction.Balanced s := by
  unfold Reheat.Reconstruction.Balanced at h ⊢
  have h₁ := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => Heat.Sign.append b s i = true)
  have h₂ := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => s i = true)
  have h₃ : (Finset.univ.filter fun i => Heat.Sign.append b s i = true).card =
      (Finset.univ.filter fun i => s i = true).card + 1 := by
    rw [Finset.card_filter,Finset.card_filter,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Heat.Sign.append,Fin.cons_zero,Fin.cons_succ]
    cases b <;> simp [add_comm]
  rw [Finset.card_univ,Fintype.card_fin] at h₁ h₂
  omega

/-- The covariance with a bond vanishes for a word of nonzero charge. -/
theorem covariance_unbalanced {β : ℝ} (hβ : β ∈ Set.Ioc 0 betaChi) {s : Fin n → Bool}
    (hs : ¬ Reheat.Reconstruction.Balanced s) (x : Fin n → Site) (e : LatticeBond) :
    ProbabilityTheory.covariance (Heat.cosine (charge s x)) (bondValue 2 e)
      (XY.freeState β).toMeasure = 0 := by
  have ha := Length.Return.Active.of_mem hβ
  let y : Fin (n+2) → Site := Fin.cons e.1 (Fin.cons (target e) x)
  have h₀ := Reheat.Reconstruction.unbalanced ha hs x
  have h₁ := Reheat.Reconstruction.unbalanced ha (mt (append_balanced true s) hs) y
  have h₂ := Reheat.Reconstruction.unbalanced ha (mt (append_balanced false s) hs) y
  rw [Heat.Sign.charge_positive] at h₁
  rw [Heat.Sign.charge_negative] at h₂
  have hy : Heat.Sign.tail y = x := rfl
  rw [hy] at h₁ h₂
  rw [← Heat.cosine_bond,← Heat.mark_eq_covariance,Heat.mark,h₀,zero_mul,sub_zero]
  change (NonGaussian.Bridge.Arm.readCharge _ (Heat.Kernel.word (e.1,target e) * charge s x)) = 0 at h₁
  change (NonGaussian.Bridge.Arm.readCharge _ (charge s x / Heat.Kernel.word (e.1,target e))) = 0 at h₂
  rw [mul_comm] at h₁
  change (NonGaussian.Bridge.Arm.readCharge _ (charge s x * Heat.Kernel.word (e.1,target e)) +
    NonGaussian.Bridge.Arm.readCharge _ (charge s x / Heat.Kernel.word (e.1,target e))) / 2 = 0
  rw [h₁,h₂,add_zero,zero_div]

theorem row_scale {R N : ℕ} (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (hN : 0 < N)
    (q : ℝ) : Reheat.row (Unit.T ν) q R =
      Reheat.row (Unit.T ν) (q * (Unit.T ν N / Unit.T ν R)) N := by
  have h₁ := (Unit.T_pos hν hR).ne'
  have h₂ := (Unit.T_pos hν hN).ne'
  unfold Reheat.row temperature
  congr 2
  field_simp

theorem rowed_covariance {R : ℕ} (hR : 0 < R) (q : ℝ) (z : Fin 1 → LatticeBond)
    (hμ : Row (temperature betaChi (Unit.T ν) R q) (Reheat.row (Unit.T ν) q R))
    (x : Fin (k+k) → Site) :
    rowed ν S p R hR q z (position (reciprocal R hR) ∘ x) = -(Unit.p ν R)⁻¹ *
      ((probeUnit ν S p (reciprocal R hR)).val^(k+k) *
        ProbabilityTheory.covariance (Heat.cosine (charge (ends k) x)) (bondValue 2 (z 0))
          (Reheat.row (Unit.T ν) q R).toMeasure) := by
  let μ := Reheat.row (Unit.T ν) q R
  let W := Heat.cosine (charge (ends k) x)
  let c := (probeUnit ν S p (reciprocal R hR)).val^(k+k)
  have hw (σ) : Exterior.insertion ν S p R hR (position (reciprocal R hR) ∘ x) σ = c * W σ := by
    have hc : Collision.cell (reciprocal R hR) ∘ position (reciprocal R hR) ∘ x = x :=
      funext fun i => cell_position (reciprocal R hR) (x i)
    rw [Exterior.insertion,Exterior.gridWord_eq,hc,Equator.Rigid.factor,← pow_mul,two_mul]
    rfl
  have hmean : ∫ σ, bondValue 2 (0,(z 0).2) σ ∂μ.toMeasure = ∫ σ, bondValue 2 (z 0) σ ∂μ.toMeasure := by
    have h := hμ.integral_translate (z 0).1 (bondValue 2 (0,(z 0).2)).continuous.measurable
    rw [← h]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp [bondValue_apply,target,moveSpin]
  have hm (σ) : mark μ z σ = bondValue 2 (z 0) σ - ∫ η, bondValue 2 (z 0) η ∂μ.toMeasure := by
    rw [← hmean]
    simp [mark,centered,bondValue_apply,target,moveSpin]
  have hi (F : C(SpinConfiguration 2,ℝ)) : Integrable F μ.toMeasure :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hL (F : C(SpinConfiguration 2,ℝ)) : MemLp F 2 μ.toMeasure :=
    F.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [rowed]
  congr 1
  rw [ProbabilityTheory.covariance_eq_sub (hL W) (hL (bondValue 2 (z 0)))]
  simp only [hw]
  change ∫ σ, mark μ z σ * (c * W σ) ∂μ.toMeasure = _
  have he (σ) : mark μ z σ * (c * W σ) = c * (W σ * bondValue 2 (z 0) σ -
      (∫ η, bondValue 2 (z 0) η ∂μ.toMeasure) * W σ) := by rw [hm]; ring
  simp only [he]
  rw [integral_const_mul]
  refine congrArg (c * ·) ?_
  have h₁ : Integrable (fun σ => W σ * bondValue 2 (z 0) σ) μ.toMeasure := hi (W * bondValue 2 (z 0))
  rw [integral_sub h₁ ((hi W).const_mul _),integral_const_mul,
    mul_comm (∫ η, bondValue 2 (z 0) η ∂μ.toMeasure)]
  rfl

/-- The inserted covariance on the scale R through the scale N. -/
theorem inserted_scale (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) {N : ℕ} (hN : 0 < N) (x : Fin (k+k) → Site)
    (z : Site) (j : Fin 3) (w : ℝ)
    (hμ : Row (temperature betaChi (Unit.T ν) N ((t+w) * (Unit.T ν N / Unit.T ν (u i))))
      (Reheat.row (Unit.T ν) ((t+w) * (Unit.T ν N / Unit.T ν (u i))) N)) :
    Heat.inserted h i (ends k) x z j w =
      -(((probeUnit ν S p (reciprocal (u i) (h.pos i))).val /
        (probeUnit ν S p (reciprocal N hN)).val)^(k+k) * (Unit.p ν N / Unit.p ν (u i))) *
        rowed ν S p N hN ((t+w) * (Unit.T ν N / Unit.T ν (u i))) (fun _ => (z,j))
          (position (reciprocal N hN) ∘ x) := by
  rw [rowed_covariance hN _ _ hμ,Heat.inserted,Heat.Layer.multiplier,
    row_scale hν (h.pos i) hN]
  have h₁ := (Unit.p_pos hν N).ne'
  have h₂ := (Unit.p_pos hν (u i)).ne'
  have h₃ : (probeUnit ν S p (reciprocal N hN)).val^(k+k) ≠ 0 :=
    pow_ne_zero _ (probeUnit _ _ _ _).property.ne'
  rw [div_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
