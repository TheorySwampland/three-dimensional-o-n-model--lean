module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.DLR

/-! On the kernel of root conditioning, a right inverse for the
ordinary difference from the identity forces the first surviving
defect to vanish. No norm on the formal reading is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Filter MvPowerSeries
open scoped Topology

variable {ι : Type} [Fintype ι] {E W : Type*} [AddCommGroup W] [Module (MvPowerSeries ι ℝ) W]
    {F : ι → MvPowerSeries ι ℝ} {R : Reverse.System F E W}

def Resolves (R : Reverse.System F E W) : Prop :=
  ∀ w, R.condition 0 w = 0 → ∃ u, R.condition 0 u = 0 ∧
    R.initial (u - R.backward u) = R.initial w

theorem parent_zero (R : Reverse.System F E W) : R.parent 0 = 0 := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (R.root 0)
  have he := hn (n+1) (Nat.le_succ _)
  rwa [Function.iterate_succ_apply',hn n le_rfl] at he

theorem Resolves.vanish (h : Resolves R) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (i : Site) (w : W) (hw : R.condition i w = 0) : R.value w = 0 := by
  have aux (k : ℕ) : ∀ d : ι →₀ ℕ, d.degree = k →
      ∀ j v, R.condition j v = 0 → coeff d (R.value v) = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rintro d rfl j v hv
      have he (a : ι →₀ ℕ) (ha : a.degree < d.degree) :
          ∀ j y, R.condition j y = 0 → coeff a (R.value y) = 0 := ih a.degree ha a rfl
      have hl (a : ι →₀ ℕ) (ha : a.degree < d.degree) (y) : coeff a (R.defect 0 y) = 0 := by
        rw [R.defect_apply,← map_sub]
        exact he a ha 0 _ (R.centered _ _)
      obtain ⟨n,hn⟩ := (R.root j).exists
      have hy := R.ancestor hv n
      rw [hn] at hy
      obtain ⟨u,hu,hm⟩ := h _ hy
      have hb := R.deleted hu
      rw [parent_zero R] at hb
      have ht : R.condition 0 (u - R.backward u) = 0 := by rw [map_sub,hu,hb,sub_zero]
      have hr (x : W) (hx : R.condition 0 x = 0) :
          coeff d (R.value x) = coeff d (R.defect 0 (R.embed (R.initial x))) := by
        rw [← R.reduce _ _ d hl,R.defect_apply,hx,map_zero,sub_zero]
      rw [R.move hz hd d he j v hv n,hr _ hy,← hm,← hr _ ht,map_sub,map_sub,sub_eq_zero]
      exact R.move hz hd d he 0 u hu 1
  ext d
  rw [map_zero]
  exact aux d.degree d rfl i w hw

theorem Resolves.decays (h : Resolves R) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) : R.Decays := by
  intro d x
  refine tendsto_const_nhds.congr fun n => ?_
  rw [R.defect_apply,← map_sub,h.vanish hz hd _ _ (R.centered 0 _),map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
