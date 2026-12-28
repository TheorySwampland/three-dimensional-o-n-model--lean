module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Calibrate
import Mathlib.Tactic.NormNum

/-! Finite probability measurements needed for the discrete
period. The same stencil identifies the response frame for
every specialization at a fixed cutoff, while the scalar
observation readings need only weak residual limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Terminal Measured Module Filter MvPowerSeries
open Reference (Letters)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open scoped Topology

variable {ι α A : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]
    {q : Letters A} {p : Pattern A → MvPowerSeries ι ℝ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α} {Y : ℕ → Table ι ℝ} {M : ℕ}

structure Probe (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ)
    (F : ι → MvPowerSeries ι ℝ) (T : Observation ι α) (Y : ℕ → Table ι ℝ) (M : ℕ) where
  row : Scalar.Row F M
  sample : ℕ → α → Scalar.Probe A × Scalar.Probe A
  marker : Table ι (Scalar.Probe A)
  metric : ℕ → Table ι (Scalar.Probe A)
  observe : ∀ (v : Scalar.View F M) (z : α) (L : Dual ℝ (Scalar.Output ι v.n)),
    let f := Scalar.evaluate p F M
    Tendsto (fun s => L (Scalar.check v.ψ T v.x z (fun j => Prod.map f f (sample s j))))
      atTop (𝓝 (L (T.seed z,0,row v)))
  insert : ∀ v : Scalar.View F M,
    let H := project v.ψ (calibrate q p F M marker)
    let D := columns (fun j i => row v i j)
    (∀ j, ∑ i, Axis.derivative v.ψ j i • H i = D (H j)) ∧
      columns H (fun i => euler v.n (v.x i)) = fun i => euler v.n (v.x i)
  axis : ∀ v : Scalar.View F M, ∃ τ : ℝ, τ ≠ 0 ∧
    Axis.Along τ (1 + columns (fun j i => row v i j))
      (fun s => project v.ψ (Detector.anchor q p F M (Y s) (metric s)))

theorem Probe.test {G : Table ι ℝ} (u : Probe q p F T Y M)
    (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hp : ∀ x, constantCoeff (p x) = frequency q x)
    (hs : ∀ i j, G i j = G j i)
    (ht : ∀ i j, Tendsto (fun s => Y s i j) atTop (𝓝 (G i j))) :
    Nonempty (Test F T hz G M) := by
  have hh : Scalar.Matches T u.row :=
    ⟨fun s j => Prod.map (Scalar.evaluate p F M) (Scalar.evaluate p F M) (u.sample s j),u.observe⟩
  obtain ⟨w,hw⟩ := hh.solve
  let K := calibrate q p F M u.marker
  let B := fun s => Detector.anchor q p F M (Y s) (u.metric s)
  have hb (s i j) : B s i j = B s j i := Detector.anchor_swap _ _ _ _ _ _ i j
  refine ⟨⟨w,K,B,hb,?_,?_⟩⟩
  · intro i j
    have h := ((ht i j).add (ht j i)).const_mul ((2:ℝ)⁻¹)
    rw [hs j i,← two_mul,inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h.congr fun s => (Detector.anchor_base q p F M hz hp (Y s) (u.metric s) i j).symm
  intro n hn ψ
  let v : Scalar.View F M := ⟨n,hn,ψ⟩
  obtain ⟨he,hg⟩ := hw v
  have hK : Frame ψ (generator T (readPair ψ ∘ w)) (project ψ K) := by
    rw [hg]
    exact ⟨calibration _ _ hz hp _ _,(u.insert v).1,(u.insert v).2⟩
  obtain ⟨τ,hτ,ha⟩ := u.axis v
  refine ⟨he,hK,compare_of_axis (he.infinitesimal (hK.initial he hd)) _ ?_ hτ ?_⟩
  · exact fun s i j => congrArg (fun z => (ψ z).val) (hb s i j)
  rw [hg]
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
