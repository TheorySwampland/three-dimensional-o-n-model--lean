module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Polynomial

/-! Finite probability tests for the analytic-generator argument.
Only the rows used in the marker evolution have prescribed limits.
The remaining scalar entries may change with the refinement as long
as their seeds and Euler residuals pass the finite tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Module Filter Terminal Measured
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open scoped Topology

variable {A ι α : Type} [Fintype A] [Fintype ι] [DecidableEq ι] {c : ℕ}
    {p : Pattern A → MvPowerSeries ι ℝ} {F : ι → MvPowerSeries ι ℝ}
    {K : Channel c A} {T : Observation ι α}

def Observes (K : Channel c A) (p : Pattern A → MvPowerSeries ι ℝ)
    (F : ι → MvPowerSeries ι ℝ) (T : Observation ι α) : Prop :=
  ∀ N : ℕ, ∃ M ≥ N, ∃ D : Scalar.Row F M,
    ∃ P : ℕ → α → Scalar.Probe A × Scalar.Probe A,
      let w := fun s z => Prod.map (Scalar.evaluate p F M) (Scalar.evaluate p F M) (P s z)
      (∀ (v : Scalar.View F M) (z : α) (L : Dual ℝ (Scalar.Output ι v.n)),
        Tendsto (fun s => L (Scalar.check v.ψ T v.x z (w s))) atTop (𝓝 (L (T.seed z,0,D v)))) ∧
      ∀ v : Scalar.View F M, Stencil.Fits v.ψ (tangent p F M) (update K _)
        (columns (fun j i => D v i j)) v.x

theorem Observes.responds (h : Observes K p F T) : Responds K p F T := by
  intro N
  obtain ⟨M,hM,D,P,hs,hv⟩ := h N
  have hh : Scalar.Matches T D :=
    ⟨fun s z => Prod.map (Scalar.evaluate p F M) (Scalar.evaluate p F M) (P s z),hs⟩
  obtain ⟨q,hq⟩ := hh.solve
  refine ⟨M,hM,q,?_⟩
  intro n hn ψ
  let v : Scalar.View F M := ⟨n,hn,ψ⟩
  obtain ⟨he,hg⟩ := hq v
  refine ⟨he,?_⟩
  have hf := hv v
  rw [← hg] at hf
  exact hf

theorem Responds.observes (h : Responds K p F T)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E) (B : Detector A E) (t : ι → ℝ)
    (hx : ∀ i, column b B _ p i = MvPowerSeries.C (t i) + MvPowerSeries.X i) :
    Observes K p F T := by
  intro N
  obtain ⟨M,hM,q,hq⟩ := h N
  let D : Scalar.Row F M := fun v i j => readPair v.ψ (q (T.shift (T.row i) j))
  let R := Scalar.evaluate p F M
  have he (z : α) : ∃ w : Scalar.Probe A × Scalar.Probe A, Prod.map R R w = q z := by
    obtain ⟨g,hg⟩ := Scalar.onto b B p F M t hx (q z).1
    obtain ⟨a,ha⟩ := Scalar.onto b B p F M t hx (q z).2
    exact ⟨(g,a),Prod.ext hg ha⟩
  choose w hw using he
  refine ⟨M,hM,D,fun _ => w,?_,fun v => (hq v.n v.bound v.ψ).2⟩
  intro v z L
  have hc : Scalar.check v.ψ T v.x z q = (T.seed z,0,D v) := by
    obtain ⟨h₀,h₁⟩ := (hq v.n v.bound v.ψ).1 z
    rw [Scalar.check_apply]
    refine Prod.ext h₀ (Prod.ext (sub_eq_zero.mpr h₁) rfl)
  exact tendsto_const_nhds.congr fun _ => congrArg L
    (hc.symm.trans (congrArg (Scalar.check v.ψ T v.x z) (funext hw).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
