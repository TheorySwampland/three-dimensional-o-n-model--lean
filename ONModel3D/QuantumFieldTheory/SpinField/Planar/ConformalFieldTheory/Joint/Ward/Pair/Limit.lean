module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Pair

/-! # The local law while one label is replaced by pairs

The values and first derivatives of the pair words converge. The charge
of the pairs converges as well, because the gradient of the cutoff only
sees separated positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

variable {G : Mixed} {ι : Type} [Fintype ι] {n : ℕ} {x : Config 2 (n+1)} {m : Label}
  {Δ Bj Bt : ℝ} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {D : Pairs ι}

namespace Pairs

theorem Splits.value_tendsto (hD : D.Splits G m) (l : Fin n → Label)
    (hx : Function.Injective x) :
    Tendsto (fun h => D.value G h l x) (𝓝[>] 0) (𝓝 (G (n+1) (Fin.cons m l) x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  refine (hD n l [] {x} isCompact_singleton (by simpa using hx) ε hε).mono fun h hh => ?_
  rw [Real.dist_eq]
  exact hh x (Set.mem_singleton x)

theorem Splits.derivative_tendsto (hD : D.Splits G m) (l : Fin n → Label)
    (hx : Function.Injective x) (u : Config 2 (n+1)) :
    Tendsto (fun h => fderiv ℝ (D.value G h l) x u) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (G (n+1) (Fin.cons m l)) x u)) := by
  have hu : u = ∑ i, ∑ j, u i j • (Pi.single i (Pi.single j 1) : Config 2 (n+1)) := by
    conv_lhs => rw [← Finset.univ_sum_single u]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [pi_eq_sum_univ' (u i)]
    funext k
    by_cases h : k = i
    · subst k
      simp [Finset.sum_apply]
    · simp [Finset.sum_apply, h]
  have he (E : Config 2 (n+1) →L[ℝ] ℝ) :
      E u = ∑ i, ∑ j, u i j * E (Pi.single i (Pi.single j 1)) := by
    conv_lhs => rw [hu]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [he]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  refine (hD n l [(i,j)] {x} isCompact_singleton (by simpa using hx) ε hε).mono fun h hh => ?_
  rw [Real.dist_eq]
  exact hh x (Set.mem_singleton x)

theorem value_derivative (hG : IsPolarized G) (l : Fin n → Label) {h : ℝ}
    (hi : ∀ k, Function.Injective (D.point h x k)) (j : Fin n) (v : Point 2) :
    fderiv ℝ (D.value G h l) x (Pi.single j.succ v) = ∑ k, D.factor k h *
      fderiv ℝ (G (n+2) (D.word l k)) (D.point h x k) (Pi.single j.succ.succ v) := by
  have hf (k : ι) := ((hG.differentiableAt (D.word l k) (hi k)).hasFDerivAt.comp x
    (D.point_derivative h x k)).const_mul (D.factor k h)
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hf k
  change fderiv ℝ (fun z => ∑ k, D.factor k h * G (n+2) (D.word l k) (D.point h z k)) x _ = _
  refine (congrArg (fun E : Config 2 (n+1) →L[ℝ] ℝ => E (Pi.single j.succ v)) hs.fderiv).trans ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    Stress.WardFlux.StressAction.duplicate_single]

/-- The pairs carry the variation of every other insertion. -/
theorem response_value (hG : IsPolarized G) (g : Generator 2) (l : Fin n → Label) {h : ℝ}
    (hi : ∀ k, Function.Injective (D.point h x k)) (j : Fin n) :
    ∑ k, D.factor k h * response G Δ g (D.word l k) (D.point h x k) j.succ.succ =
      fderiv ℝ (D.value G h l) x (Pi.single j.succ (g.velocity (x j.succ))) +
        CurrentStressKernel.dimension (fun _ => Δ) (l j) * g.dilation (x j.succ) *
          D.value G h l x +
        D.value G h (Function.update l j
          (CurrentStressKernel.rotate (g.rotation (x j.succ)) (l j))) x := by
  have hw (k : ι) : D.word l k j.succ.succ = l j := by
    simp only [word, Fin.cons_succ]
  have hu (k : ι) (q : Label) :
      Function.update (D.word l k) j.succ.succ q = D.word (Function.update l j q) k := by
    simp only [word, Fin.cons_update]
  rw [value_derivative hG l hi, value, value, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [response, position_derivative (hG.differentiableAt _ (hi k)), hw, hu, point_succ]
  ring

theorem Splits.response_tendsto (hD : D.Splits G m) (hG : IsPolarized G) (g : Generator 2)
    (l : Fin n → Label) (hx : Function.Injective x) (j : Fin n) :
    Tendsto (fun h => ∑ k, D.factor k h *
      response G Δ g (D.word l k) (D.point h x k) j.succ.succ) (𝓝[>] 0)
        (𝓝 (response G Δ g (Fin.cons m l) x j.succ)) := by
  have hd := hD.derivative_tendsto l hx (Pi.single j.succ (g.velocity (x j.succ)))
  have hv := (hD.value_tendsto l hx).const_mul
    (CurrentStressKernel.dimension (fun _ => Δ) (l j) * g.dilation (x j.succ))
  have hr := hD.value_tendsto (Function.update l j
    (CurrentStressKernel.rotate (g.rotation (x j.succ)) (l j))) hx
  have he : response G Δ g (Fin.cons m l) x j.succ = _ + _ + _ := rfl
  rw [he, position_derivative (hG.differentiableAt _ hx), Fin.cons_succ, ← Fin.cons_update]
  exact ((hd.add hv).add hr).congr' ((D.distinct hx).mono fun h hi =>
    (response_value hG g l hi j).symm)

/-- The charge density of the pairs, read at the center. -/
def density (D : Pairs ι) (G : Mixed) (g : Generator 2) (l : Fin n → Label)
    (x : Config 2 (n+1)) (f : Point 2 → ℝ) (h : ℝ) (y : Point 2) : ℝ :=
  ∑ a, ∑ b, fderiv ℝ f y (axis a) * g.velocity y b *
    D.value G h (Fin.cons (CurrentStressKernel.tensor a b) l)
      (Fin.cons (x 0) (Fin.cons y (Fin.tail x)))

/-- The charge density with the replaced label in front. -/
def center (G : Mixed) (m : Label) (g : Generator 2) (l : Fin n → Label)
    (x : Config 2 (n+1)) (f : Point 2 → ℝ) (y : Point 2) : ℝ :=
  ∑ a, ∑ b, fderiv ℝ f y (axis a) * g.velocity y b *
    G (n+2) (Fin.cons m (Fin.cons (CurrentStressKernel.tensor a b) l))
      (Fin.cons (x 0) (Fin.cons y (Fin.tail x)))

end Pairs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
