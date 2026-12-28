module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArrayPrediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift

/-! # Strict prediction gain and internal averaging -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

section

open Construction.Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q C : ℝ} {r L : ℕ} {X : Observable}

/-- Prediction on the remote wall is charged to prediction in the original cube. -/
def Gain (ν : ProbabilityMeasure (SpinConfiguration 2)) (q C : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ r in atTop, ∀ X : Observable, IsBoundedObservable X → DependsOn X (box r : Set Site) →
    Invariant X → (∫ σ, X σ ∂ν.toMeasure) = 0 → ∀ L : ℕ, k*r ≤ L →
      prediction X L ≤ C * ((r : ℝ) / L) ^ q * prediction X r

private theorem convert_gain {F D : ℝ} {b : ℕ} {P Y : ℝ} (hl : 0 < L)
    (he : (L:ℝ)^q * Y ≤ F * ((((b*r:ℕ):ℝ)^q) * (D*P) + C * (r:ℝ)^q * P)) :
    Y ≤ (F * ((b:ℝ)^q * D + C)) * ((r:ℝ)/L)^q * P := by
  have hL := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl) q
  apply le_of_mul_le_mul_left _ hL
  refine he.trans_eq ?_
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  field_simp

/-- Start the shell comparison at a fixed multiple of the support radius.
The initial cost passes by the bounded-observable comparison. The mirror
term uses the strict scalar gain, so the same exponent holds at every
larger prediction radius. -/
theorem gain (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ q C : ℝ, ∃ k : ℕ, 1 < q ∧ 0 < C ∧ 0 < k ∧ Gain ν q C k := by
  obtain ⟨ε,C,hε,hC,k,he⟩ := evenGain hν ht
  let b := k + 1
  let q := 1 + ε
  have hb : 0 < b := Nat.succ_pos _
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨D,hD,hc⟩ := predictionComparison ht
  obtain ⟨F,hF,hf⟩ := Shell.transfers hν ht hq.le
  have hlarge : Tendsto (fun r : ℕ => b*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r hb) tendsto_id
  refine ⟨q,F * ((b:ℝ)^q * D + C),2*b,by unfold q; linarith,by positivity,by positivity,?_⟩
  filter_upwards [he,hc,hlarge.eventually hf,eventually_gt_atTop 0] with r he' hc' hf' hr
  intro X hX hS hI hz L hL
  rw [mul_assoc] at hL
  have hbr := Nat.le_mul_of_pos_left r hb
  have hL' : 0 < L := by omega
  have hd : prediction X (b*r) ≤ D * prediction X r := hc' X hX hS _ hbr
  have ha (s : ℕ) (hs : 2*(b*r) ≤ s) (_ : s ≤ L) :
      (s:ℝ)^q * Shell.mirror ν X s ≤ C * (r:ℝ)^q * prediction X r := by
    have hks : k*r ≤ s :=
      (Nat.mul_le_mul_right r (show k ≤ b by unfold b; omega)).trans (by omega)
    have hp := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < s)) q
    have h := he' X (inBox_bounded ν hX hS) hI hz s hks
    refine (mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_
    change (s:ℝ)^q * (C * ((r:ℝ)/s)^q * prediction X r) = _
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    field_simp
  have hp : 0 ≤ prediction X r := prediction_nonneg ..
  have hh := hf' L hL X hX (dependsOn_box_mono hbr hS) _ (by positivity) ha
  apply convert_gain hL'
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) le_rfl) hF.le)

end

section

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Shell.Visitor (physical)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r : ℕ}

theorem mean_average (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X) :
    (∫ σ, internalAverage X σ ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure := by
  have he (g : SpinGroup 2) : (∫ σ, X (rotateConfig (spinAction g) σ) ∂ν.toMeasure) =
      ∫ σ, X σ ∂ν.toMeasure := by
    have hp := (Threshold.reflected hν).2.1 (spinAction g)
    have hi := integral_map hp.aemeasurable hX.1.aestronglyMeasurable
    rw [hp.map_eq] at hi
    exact hi.symm
  rw [integral_internalAverage hX]
  simp only [he, integral_const, probReal_univ, one_smul]

/-- The second slot is already invariant under the entire orthogonal group.
The first slot may be arbitrary, including a word of labeled spins. -/
theorem pairing_average (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hY : IsScalarProbe Y) :
    pairing ν X Y = pairing ν (internalAverage X) Y := by
  have he := mean_average hν (hY.bounded.mul hX)
  rw [internalAverage_mul hY] at he
  simpa only [pairing,mul_comm] using he.symm

theorem physical_scalar (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (w : ℕ+)
    (A : Tensor) : IsScalarProbe (physical Δ B z b w A) := by
  refine ⟨IsBoundedObservable.of_continuous (Shell.Visitor.physical_continuous ..),
    ⟨_,Shell.Visitor.physical_local ..⟩,?_⟩
  intro O σ τ h
  have he (ρ : SpinConfiguration 2) := congrFun (Shell.Visitor.physical_eq Δ B z b w A).symm ρ
  apply mul_left_cancel₀ (Shell.Visitor.ratio_pos Δ z b w).ne'
  simp only [Pi.smul_apply,smul_eq_mul] at he
  rw [he,he,(template_scalar Δ B z w A).orthogonal O σ τ h]

theorem shift_scalar (u : Site) (hY : IsScalarProbe Y) :
    IsScalarProbe (QFTInfra.LatticeMaximalCorrelation.shift u Y) := by
  have h := hY.cylinder.shifted u
  refine ⟨h.1,h.2,fun O σ τ he => ?_⟩
  exact hY.orthogonal O (StatisticalMechanics.shift u σ) (StatisticalMechanics.shift u τ)
    (fun x => he (u+x))

theorem polar_price (a : Fin 3) (hX : IsBoundedObservable X) (r : ℕ) :
    prediction (polar a X) r ≤ (Fintype.card Signs : ℝ) * prediction X r := by
  let F (s : Signs) : Observable := sign s a • fun σ => X (σ ∘ lattice s)
  have he : polar a X = ∑ s, F s := by
    funext σ
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine (prediction_finsetSum_le r F
    (fun s => (hX.reindex (lattice s)).smul (sign s a)) Finset.univ).trans_eq ?_
  simp only [F,prediction_smul,abs_sign,lattice,prediction_signedPermutation,one_mul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem average_price (a : Fin 3) (hX : IsBoundedObservable X) (hr : 0 < r)
    (hs : DependsOn X (box r : Set Site)) :
    prediction (internalAverage (polar a X)) r ≤ (Fintype.card Signs : ℝ) * prediction X r :=
  (Mesh.Root.prediction_internalAverage_le hr (polar_bounded a hX)
    (polar_support a hs)).trans (polar_price a hX r)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
