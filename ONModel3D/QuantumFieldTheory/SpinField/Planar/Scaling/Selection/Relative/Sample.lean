module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Motion

/-! The columns before and after one report are read with exactly
the same linear combinations of real pattern probabilities. Both
the set of samples and their weights may change with the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Module Filter Reference MvPowerSeries
open scoped Classical Topology

variable {A ι E : Type} [Fintype A] [MeasurableSpace A] {c : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Channel c A} {b : Basis ι ℝ E} {D : Detector A E}
    {p : Pattern A → MvPowerSeries ι ℝ}
    {σ I : Type*} {l : Filter σ} {q : σ → I → Letters A}
    {L : (ι →₀ ℕ) → σ → (I → ℝ) →ₗ[ℝ] ℝ}

/-- Coefficient readings on actual probability laws. -/
def Reads (l : Filter σ) (q : σ → I → Letters A)
    (L : (ι →₀ ℕ) → σ → (I → ℝ) →ₗ[ℝ] ℝ) (p : Pattern A → MvPowerSeries ι ℝ) : Prop :=
  ∀ x d, Tendsto (fun s => L d s (fun i => frequency (q s i) x)) l (𝓝 (coeff d (p x)))

omit [Fintype A] in
private theorem test_limit {Y : Type*} [Fintype Y] (x : Y → Pattern A) (w : Y → ℝ)
    (h : Reads l q L p) (d : ι →₀ ℕ) :
    Tendsto (fun s => L d s (fun i => ∑ y, frequency (q s i) (x y) * w y)) l
      (𝓝 (coeff d (∑ y, p (x y) * C (w y)))) := by
  simp only [map_sum,coeff_mul_C]
  refine (tendsto_finsetSum _ (fun y _ => (h (x y) d).mul_const (w y))).congr ?_
  intro s
  have he : (fun i => ∑ y, frequency (q s i) (x y) * w y) =
      ∑ y, w y • (fun i => frequency (q s i) (x y)) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem Reads.column (h : Reads l q L p) (b : Basis ι ℝ E) (D : Detector A E)
    (i : ι) (d : ι →₀ ℕ) :
    Tendsto (fun s => L d s (fun z => b.repr (D.read (q s z)) i)) l
      (𝓝 (coeff d (Letter.column b D _ p i))) := by
  refine (test_limit (fun v => ⟨D.sites,v⟩) (fun v => b.repr (D.test v) i) h d).congr ?_
  intro s
  congr 1
  funext z
  rw [← show Letter.column b D ℝ (frequency (q s z)) i =
    b.repr (D.read (q s z)) i from congrFun (column_read b D _) i,column_apply]
  simp

variable [MeasurableSingletonClass A]

theorem Reads.next (h : Reads l q L p) (K : Channel c A) :
    Reads l (fun s i => K.push (q s i)) L (update K _ p) := by
  intro x d
  refine (test_limit (fun v => ⟨K.support x.1,v⟩)
    (fun v => (K.block x.1 v).mass x.2) h d).congr ?_
  intro s
  congr 1
  funext z
  rw [← update_frequency,update_apply]
  simp

theorem Reads.carries [l.NeBot] (h : Reads l q L p)
    {F : ι → MvPowerSeries ι ℝ}
    (h' : Reads l (fun s i => K.push (q s i)) L (fun x => subst (step F) (p x))) :
    Carries K p F := by
  intro x
  ext d
  exact tendsto_nhds_unique (h.next K x d) (h' x d)

theorem Reads.drift (h : Reads l q L p) (K : Channel c A) (b : Basis ι ℝ E)
    (D : Detector A E) (i : ι) (d : ι →₀ ℕ) :
    Tendsto (fun s => L d s (fun z => b.repr (D.read (K.push (q s z)) - D.read (q s z)) i))
      l (𝓝 (coeff d (force K b D p i))) := by
  rw [force,Pi.sub_apply,map_sub]
  refine (((h.next K).column b D i d).sub (h.column b D i d)).congr ?_
  intro s
  simp only [map_sub,Finsupp.sub_apply]
  rw [← map_sub]
  rfl

theorem Reads.flat [l.NeBot] (h : Reads l q L p)
    (he : ∀ i j : ι, Tendsto
      (fun s => L (Finsupp.single j 1) s
        (fun z => b.repr (D.read (K.push (q s z)) - D.read (q s z)) i)) l (𝓝 0)) (i j : ι) :
    constantCoeff (pderiv j (force K b D p i)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv,zero_add,
    tendsto_nhds_unique (h.drift K b D i _) (he i j),zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
