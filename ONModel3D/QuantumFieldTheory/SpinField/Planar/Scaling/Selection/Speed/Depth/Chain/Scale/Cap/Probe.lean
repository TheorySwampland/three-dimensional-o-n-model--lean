module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Convergence

/-! A local identifying condition can be enforced by one extra
record coordinate that vanishes on every late step of the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap

open Asymptotics Critical Filter MeasureTheory NonGaussian UniqueCFT.Rigidity
open scoped Topology

def Identifies (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (P : FieldLaw 2) (s₀ ℓ : ℝ) {E : Type*} [NormedAddCommGroup E]
    (Z : ℕ → E) (z : E) : Prop :=
  ∃ W : ℕ → Prop, (∀ᶠ n in Depth.visit ν S p P s₀ ℓ, W n ∧ W (n+1)) ∧
    ∀ a : ℕ → ℕ, Tendsto a atTop atTop → (∀ᶠ n in atTop, W (a n)) →
      Tendsto (Z ∘ a) atTop (𝓝 z) →
      Tendsto (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (a j))) atTop (𝓝 P)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ}
    {E B : Type*} [NormedAddCommGroup E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] {G : B → B →L[ℝ] B →L[ℝ] ℝ} {f : B → B}
    {Z : ℕ → E} {z : E}

theorem local_probe
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hread : Tendsto Z (Depth.visit ν S p P s₀ ℓ) (𝓝 z))
    (hident : Identifies ν S p P s₀ ℓ Z z)
    (hchart : ∀ k : ℕ, 0 < k →
      let l := Depth.visit ν S p P s₀ ℓ
      let u := cost H β s₀ ℓ
      ∃ (w : ℕ → ℝ) (x : ℕ → B), (∀ n, 0 ≤ w n) ∧
        (∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧ w =O[l] r) ∧
        (fun n => Z (n+1) - Z n) =O[l] w ∧
        ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift l x w (fun n => u n ^ k) f c b) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) P ∧ clusterLaws ν S p = {P} := by
  classical
  obtain ⟨W,hW,hidentify⟩ := hident
  let mark (n : ℕ) : ℝ := if W n then 0 else 1
  let record (n : ℕ) := (Z n, mark n)
  have hmark : Tendsto mark (Depth.visit ν S p P s₀ ℓ) (𝓝 0) :=
    tendsto_const_nhds.congr' (hW.mono fun n hn => (ite_eq_left hn.1).symm)
  refine Cap.probe (Z := record) (z := (z,0)) hν hS hp hP hℓ hβ hH hv h hf
    (hread.prodMk_nhds hmark) ?_ ?_
  · intro a ha hz
    have hma : Tendsto (mark ∘ a) atTop (𝓝 0) :=
      (continuous_snd.tendsto (z,(0:ℝ))).comp hz
    have hWa : ∀ᶠ n in atTop, W (a n) := by
      filter_upwards [hma.eventually (gt_mem_nhds zero_lt_one)] with n hn
      by_contra hw
      change mark (a n) < 1 at hn
      rw [show mark (a n) = 1 from ite_eq_right hw] at hn
      exact lt_irrefl _ hn
    exact hidentify a ha hWa ((continuous_fst.tendsto (z,(0:ℝ))).comp hz)
  · intro k hk
    obtain ⟨w,x,hw,hr,hjump,hdrift⟩ := hchart k hk
    refine ⟨w,x,hw,hr,?_,hdrift⟩
    obtain ⟨C,_,hC⟩ := hjump.exists_pos
    refine IsBigO.of_bound C ?_
    filter_upwards [hC.bound,hW] with n hn hWn
    change ‖(Z (n+1),mark (n+1)) - (Z n,mark n)‖ ≤ C * ‖w n‖
    simpa only [Prod.mk_sub_mk,Prod.norm_def,mark,ite_eq_left hWn.1,ite_eq_left hWn.2,
      sub_self,norm_zero,max_eq_left (norm_nonneg _)] using hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap
end
