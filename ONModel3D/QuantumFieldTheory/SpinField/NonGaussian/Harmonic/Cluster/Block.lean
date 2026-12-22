module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Result

/-! Remove the common axial normalization inside the two-block estimate. The resulting signal is bounded by one, independently of the points and word length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

structure Fits (a : Site) (r : ℕ) (t : ℝ) (x : Fin k → Site) : Prop where
  inside : ∀ i, dist (x i) a ≤ r
  gap : Scale.Gap x t

theorem Fits.isometry (h : Fits a r t x) {T : Site → Site} (ht : Isometry T) :
    Fits (T a) r t (T ∘ x) :=
  ⟨fun i => (ht.dist_eq _ _).trans_le (h.inside i),
    fun i j he => (h.gap i j he).trans_eq (ht.dist_eq _ _).symm⟩

def raw (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (x : Fin k → Site) (σ : SpinConfiguration 2) :=
  norm ν R q * observable ν R q b x σ

theorem raw_map (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (x : Fin k → Site)
    (T : Site → Site) (σ : SpinConfiguration 2) :
    raw ν R q b (T ∘ x) σ = raw ν R q b x (σ ∘ T) := by rw [raw,observable_map,raw]

theorem raw_bound (hν : IsFreeBoundaryState betaChi ν)
    (R : ℕ) (q : Fin k → Label) (b : Fin k → Fin 2) (x : Fin k → Site) (σ : SpinConfiguration 2) :
    |raw ν R q b x σ| ≤ 1 := by
  have hu : |observable ν R q b x σ| ≤ ‖Word.read ν R q x σ‖ := by
    rw [observable,Finset.abs_prod,Cartesian.read_prod,norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    unfold Cartesian.part
    split
    · exact Complex.abs_re_le_norm _
    exact Complex.abs_im_le_norm _
  have hp := norm_pos hν R q
  rw [raw,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hu hp.le).trans_eq ?_
  rw [Word.read,norm_div,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,mul_one_div,div_self hp.ne']

def signals (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (r : ℕ) (t : ℝ)
    (a : Site) (F : SpinConfiguration 2 → ℝ) :=
  ∃ x : Fin k → Site, Fits a r t x ∧ F = raw ν R q b x

theorem family (hν : IsFreeBoundaryState betaChi ν) (R : ℕ)
    (q : Fin k → Label) (b : Fin k → Fin 2) (r : ℕ) (t : ℝ) :
    Prediction.Family ν.toMeasure r (signals ν R q b r t) := by
  have hc (x : Fin k → Site) : Continuous (raw ν R q b x) :=
    continuous_const.mul (observable_cont ..)
  refine ⟨(Threshold.reflected hν).1,?_,?_,?_,?_⟩
  · rintro a _ ⟨x,hx,rfl⟩
    refine ⟨(hc x).measurable,(hc x).memLp_of_hasCompactSupport (.of_compactSpace _),?_⟩
    exact fun _ _ he => congrArg (norm ν R q * ·)
      (observable_local ν R q b x (fun i => Metric.mem_closedBall.mpr (hx.inside i)) he)
  · rintro _ _ ⟨x,_,rfl⟩
    have hh := variance_le_sq_of_bounded (μ := ν.toMeasure) (X := raw ν R q b x)
      (a := -1) (b := 1) (.of_forall fun σ => abs_le.mp (raw_bound hν R q b x σ)) (hc x).aemeasurable
    exact hh.trans_eq (by norm_num)
  · rintro a _ ⟨x,hx,rfl⟩ z
    exact ⟨_,hx.isometry (isometry_add_left z),funext fun σ => (raw_map ν R q b x (z + ·) σ).symm⟩
  rintro _ _ ⟨x,hx,rfl⟩ n _ d
  exact ⟨_,hx.isometry (n.mirror_isometry d),funext fun σ => (raw_map ν R q b x _ σ).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
