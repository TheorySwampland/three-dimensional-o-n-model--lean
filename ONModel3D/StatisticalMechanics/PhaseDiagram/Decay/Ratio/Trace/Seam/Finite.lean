module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Measure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusLimit
public import Mathlib.MeasureTheory.Constructions.Pi

/-! The tables of a dyadic torus. Two tables integrate to the reflected pairing in the
periodic state when all letters lie on one side of the plane, seamfield.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open MeasureTheory MvPolynomial
open StatisticalMechanics.LeeYang (prior)
open LayerBridge.Capacity (exchange continuous_exchange)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate InnerProductSpace NNReal

section
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N}

/-- Two tables integrate to the pairing of the two sides. -/
theorem integral_tables (hij : i ≠ j) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I)
    (κ : ℝ) (F G : Word) :
    ∫ A, read A F * read A G ∂tables i j u v J b ρ κ =
      κ ^ 2 * ∫ p, (weighted i j u v J ρ F p.1 * conj (weighted i j u v J ρ G p.2)).re *
        Real.exp (∑ x, b x * (⟪(p.1 x).val, (p.2 x).val⟫_ℝ - 1)) ∂(prior I N).prod (prior I N) := by
  have hm : Measurable fun A : Table => read A F * read A G :=
    (measurable_read F).mul (measurable_read G)
  rw [tables, integral_map (measurable_record hij u v J b ρ κ).aemeasurable
    hm.aestronglyMeasurable]
  have h1 (q : Record I N) : read (record i j u v J b ρ κ q) F * read (record i j u v J b ρ κ q) G =
      κ ^ 2 * (half i j u v J b ρ F q * conj (half i j u v J b ρ G q)).re := by
    rw [read_eq_half hij, read_eq_half hij, half_real hij,
      ← Complex.conj_eq_iff_re.mp (half_real hij u v J b ρ F q), Complex.re_ofReal_mul,
      Complex.ofReal_re]
    ring
  simp only [h1]
  rw [integral_const_mul]
  congr 1
  have h2 : Integrable (fun q => half i j u v J b ρ F q * conj (half i j u v J b ρ G q))
      (law N b) := (memLp_half hij u v J b ρ F).integrable_mul (memLp_half hij u v J b ρ G).star
  have h3 := integral_re h2
  simp only [RCLike.re_to_complex] at h3
  have hc : Continuous fun p : (I → Spin N) × (I → Spin N) =>
      weighted i j u v J ρ F p.1 * conj (weighted i j u v J ρ G p.2) *
        (Real.exp (∑ x, b x * (⟪(p.1 x).val, (p.2 x).val⟫_ℝ - 1)) : ℂ) := by
    have hs (x : I) : Continuous fun p : (I → Spin N) × (I → Spin N) =>
        ⟪(p.1 x).val, (p.2 x).val⟫_ℝ :=
      (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst)).inner
        (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd))
    exact (((continuous_weighted i j u v J ρ F).comp continuous_fst).mul
      (Complex.continuous_conj.comp ((continuous_weighted i j u v J ρ G).comp
        continuous_snd))).mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_finsetSum _ fun x _ => continuous_const.mul ((hs x).sub continuous_const))))
  have h4 := integral_re (hc.integrable_of_hasCompactSupport
    (μ := (prior I N).prod (prior I N)) (.of_compactSpace _))
  simp only [RCLike.re_to_complex] at h4
  rw [h3, integral_half hij, ← h4]
  exact integral_congr_ae (.of_forall fun p => Complex.re_mul_ofReal _ _)

omit [DecidableEq I] in
/-- The integral over a configuration on two halves. -/
theorem integral_halves {T : Type} [Fintype T] (e : I ⊕ I ≃ T) (Φ : (T → Spin N) → ℝ) :
    ∫ η, Φ η ∂spinProduct N T =
      ∫ p, Φ (Sum.elim p.1 p.2 ∘ e.symm) ∂(prior I N).prod (prior I N) := by
  rw [← integral_spinProduct_reindex e.symm Φ]
  have h := (measurePreserving_sumPiEquivProdPi_symm fun _ : I ⊕ I => sphereLaw N).integral_comp'
    fun ζ : I ⊕ I → Spin N => Φ (ζ ∘ e.symm)
  rw [← h]
  refine integral_congr_ae (.of_forall fun p => congrArg (fun ζ => Φ (ζ ∘ e.symm)) ?_)
  funext x
  cases x <;> rfl

end

/-- A word depends only on the spins at its letters. -/
theorem observe_congr {N : ℕ+} {i j : Fin N} {S : Set Site} {W : Word}
    (hW : W ∈ supported ℝ {l : Site × Bool | l.1 ∈ S}) {σ τ : SpinConfiguration N}
    (h : Set.EqOn σ τ S) : observe i j σ W = observe i j τ W := by
  have h1 : supported ℝ {l : Site × Bool | l.1 ∈ S} ≤
      AlgHom.equalizer (observe i j σ) (observe i j τ) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨l, hl, rfl⟩
    change observe i j σ (X l) = observe i j τ (X l)
    rw [observe, observe, aeval_X, aeval_X, letter, letter, h hl]
  exact h1 hW

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N}
  {L : ℕ} {k : Fin 3} {up : Bool} {m : ℤ} {β : ℝ}

/-- The couplings of the seam. -/
def seamWeight (β : ℝ) (H : Halves L k up m I E) (x : I) : ℝ≥0 := β.toNNReal * H.b x

/-- The normalization of the tables. -/
def scale (N : ℕ+) (β : ℝ) (H : Halves L k up m I E) : ℝ :=
  √(Real.exp (∑ x, (seamWeight β H x : ℝ)) / torusPartition N β (dyadicProjection L))

omit [DecidableEq I] in
theorem scale_pos (N : ℕ+) (β : ℝ) (H : Halves L k up m I E) : 0 < scale N β H :=
  Real.sqrt_pos.mpr (div_pos (Real.exp_pos _) (torusPartition_pos N β _))

/-- The glue of the tables of a torus. -/
theorem glue_tables (hij : i ≠ j) (hβ : 0 ≤ β) (H : Halves L k up m I E) {ρ : Site → I}
    {S : Set Site} (hρ : ∀ y ∈ S, H.lower (ρ y) = dyadicProjection L y) {F G : Word}
    (hF : F ∈ supported ℝ {l : Site × Bool | l.1 ∈ S})
    (hG : G ∈ supported ℝ {l : Site × Bool | l.1 ∈ S}) :
    ∫ A, read A F * read A G ∂tables i j H.u H.v (fun _ => β) (seamWeight β H) ρ (scale N β H) =
      reflected i j (torusState N β (dyadicProjection L)) k (height up m) F G := by
  let π := dyadicProjection L
  let Z := torusPartition N β π
  have hZ : 0 < Z := torusPartition_pos N β π
  let e : I ⊕ I ≃ DyadicTorus L := Equiv.ofBijective _ H.bijective
  have hcF : Continuous fun σ : SpinConfiguration N => observe i j σ F := continuous_observe i j F
  have hcG : Continuous fun σ : SpinConfiguration N =>
      observe i j (σ ∘ (Normal.axis k).mirror (height up m)) G :=
    (continuous_observe i j G).comp (continuous_pi fun x => continuous_apply _)
  have hψ : Continuous fun σ : SpinConfiguration N => (observe i j σ F *
      conj (observe i j (σ ∘ (Normal.axis k).mirror (height up m)) G)).re :=
    Complex.continuous_re.comp (hcF.mul (Complex.continuous_conj.comp hcG))
  rw [integral_tables hij, reflected, torusState, integral_periodLaw π _ hψ, integral_torusLaw,
    integral_halves e, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (.of_forall fun p => ?_)
  let η : DyadicTorus L → Spin N := Sum.elim p.1 p.2 ∘ e.symm
  have hl : η ∘ H.lower = p.1 := funext fun x => by
    change Sum.elim p.1 p.2 (e.symm (e (Sum.inl x))) = _
    rw [e.symm_apply_apply]
    rfl
  have hu : η ∘ H.upper = p.2 := funext fun x => by
    change Sum.elim p.1 p.2 (e.symm (e (Sum.inr x))) = _
    rw [e.symm_apply_apply]
    rfl
  have h1 : observe i j (extendPeriod π η) F = observe i j (p.1 ∘ ρ) F := by
    refine observe_congr hF fun y hy => ?_
    rw [← hl]
    exact congrArg η (hρ y hy).symm
  have h2 : observe i j (extendPeriod π η ∘ (Normal.axis k).mirror (height up m)) G =
      observe i j (p.2 ∘ ρ) G := by
    refine observe_congr hG fun y hy => ?_
    rw [← hu]
    exact congrArg η (H.mirror (ρ y) y (hρ y hy).symm)
  have he : β * torusEnergy π η = exchange H.u H.v (fun _ => β) p.1 +
      exchange H.u H.v (fun _ => β) p.2 +
        ∑ x, (seamWeight β H x : ℝ) * ⟪(p.1 x).val, (p.2 x).val⟫_ℝ := by
    have hx (σ : I → Spin N) : exchange H.u H.v (fun _ => β) σ =
        β * exchange H.u H.v (fun _ => 1) σ := by
      simp only [exchange, Finset.mul_sum, one_mul]
    rw [H.energy, hx, hx, hl, hu, mul_add, mul_add, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [← congrFun hl x, ← congrFun hu x, seamWeight]
    push_cast
    rw [Real.coe_toNNReal β hβ, mul_assoc]
    rfl
  have hs : scale N β H ^ 2 = Real.exp (∑ x, (seamWeight β H x : ℝ)) / Z :=
    Real.sq_sqrt (div_pos (Real.exp_pos _) hZ).le
  change scale N β H ^ 2 * _ = (observe i j (extendPeriod π η) F *
    conj (observe i j (extendPeriod π η ∘ (Normal.axis k).mirror (height up m)) G)).re *
      Real.exp (β * torusEnergy π η) / Z
  rw [h1, h2, he, hs, Real.exp_add, Real.exp_add]
  have hw : (weighted i j H.u H.v (fun _ => β) ρ F p.1 *
      conj (weighted i j H.u H.v (fun _ => β) ρ G p.2)).re =
      (observe i j (p.1 ∘ ρ) F * conj (observe i j (p.2 ∘ ρ) G)).re *
        (Real.exp (exchange H.u H.v (fun _ => β) p.1) *
          Real.exp (exchange H.u H.v (fun _ => β) p.2)) := by
    rw [← Complex.re_mul_ofReal]
    refine congrArg Complex.re ?_
    simp only [weighted, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hx : Real.exp (∑ x, (seamWeight β H x : ℝ) * (⟪(p.1 x).val, (p.2 x).val⟫_ℝ - 1)) =
      Real.exp (∑ x, (seamWeight β H x : ℝ) * ⟪(p.1 x).val, (p.2 x).val⟫_ℝ) /
        Real.exp (∑ x, (seamWeight β H x : ℝ)) := by
    rw [← Real.exp_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  rw [hw, hx]
  have hE := (Real.exp_pos (∑ x, (seamWeight β H x : ℝ))).ne'
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
