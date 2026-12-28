module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Column

/-! Detector normalization at every order follows from the actual pinned inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor coeff_taylor letter counts)
open scoped Classical Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : Type*} {l : Filter σ} {b : Basis ι ℝ X}
    {u : ℤ → Reference.Expansion σ A X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}


open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent

variable [Fintype A] {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Cylinders A E}
    {t : Base σ V E} {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × E))}
    {m : E →L[ℝ] ℝ} {D : Detector A X} {n : σ → ℕ}

theorem Limits.read (h : Limits l b u p) (D : Detector A X)
    (j : ℤ) (i : ι) (d : ι →₀ ℕ) :
    Tendsto (fun s => coeff d (Letter.column b D _ (series b u s j) i)) l
      (𝓝 (coeff d (Letter.column b D _ (p j) i))) := by
  simp only [Letter.column_apply,map_sum,show algebraMap ℝ (MvPowerSeries ι ℝ) = C from rfl,
    coeff_mul_C]
  exact tendsto_finsetSum _ fun x _ => (h j ⟨D.sites,x⟩ d).mul_const _

theorem pinned (h : Compare.Response l n t m (B.operator D) r)
    (k : ℕ) (hk : 0 < k) (v : Fin k → X) :
    ∀ᶠ s in l, D.series (B.words t r 0) s k v = FormalMultilinearSeries.id ℝ X 0 k v := by
  cases k with
  | zero => omega
  | succ k =>
    rw [B.series]
    simp only [Base.column,FormalMultilinearSeries.add_apply,constFormalMultilinearSeries_apply_succ,
      zero_add]
    exact h.pin (k+1) v

theorem Limits.unit [l.NeBot] (h : Limits l b (B.words t r) p)
    (hr : Compare.Response l n t m (B.operator D) r)
    (i : ι) {d : ι →₀ ℕ} (hd : d ≠ 0) :
    coeff d (Letter.column b D _ (p 0) i) = coeff d (MvPowerSeries.X i) := by
  have hk := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff d).not.mpr hd)
  refine tendsto_nhds_unique (h.read D 0 i d) (tendsto_const_nhds.congr' ?_)
  let S := Finset.univ.filter (fun w : Fin d.degree → ι => counts w = d)
  have he : ∀ᶠ s in l, ∀ w ∈ S,
    D.series (B.words t r 0) s d.degree (b.equivFunL.symm.toContinuousLinearMap ∘ letter w) =
      FormalMultilinearSeries.id ℝ X 0 d.degree
        (b.equivFunL.symm.toContinuousLinearMap ∘ letter w) :=
    (eventually_all_finset S).mpr (fun w _ => pinned hr _ hk _)
  filter_upwards [he] with s hs
  rw [measured,← identity b i rfl hk]
  exact Finset.sum_congr rfl fun w hw => by rw [hs w hw]

theorem Limits.normal [l.NeBot] (h : Limits l b (B.words t r) p)
    (hr : Compare.Response l n t m (B.operator D) r) (i : ι) :
    Letter.column b D _ (p 0) i =
      C (constantCoeff (Letter.column b D _ (p 0) i)) + MvPowerSeries.X i := by
  ext d
  by_cases hd : d = 0
  · simp [hd,coeff_zero_eq_constantCoeff_apply]
  rw [map_add,coeff_C_of_ne_zero hd,zero_add,h.unit hr i hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
