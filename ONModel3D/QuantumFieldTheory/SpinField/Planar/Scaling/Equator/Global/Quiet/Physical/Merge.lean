module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At each regular ratio the uncut lattice increment converges to
the original physical charge. The slit is chosen after the error
tolerance and before the lattice cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter StatisticalMechanics MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open NonGaussian (betaChi)
open Plane (entropy)
open Price (Shape)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : H} {P : Net H} {N : ℕ → ℝ}
    {F G : ℝ → Set ℂ} {R r d κ : ℝ} {b : Prop}

theorem Label.condition (q : Label Ω (planeNet P) F G κ)
    (hν : IsFreeBoundaryState betaChi ν)
    (h : Curve.PairTransfer (entropy ν) N Ω (planeNet P)) (hN : ∀ n, 0 < N n)
    (hn : Tendsto N atTop atTop) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet P)) (hc : ∀ r : ℝ, 0 < r → CircleCover (planeNet P) r)
    (hl : HorizontalRemoval P) (hr : PlanarRigid Ω (planeNet P))
    (hf : Nested F) (hg : Nested G)
    (hfg : Facing (F κ) (G κ)) (hgf : Facing (G κ) (F κ))
    (hκ : κ ∈ Ioo (1:ℝ) 2)
    (g : Shape R r d b (F κ \ G κ) (F κ ∩ G κ) (G κ \ F κ)) :
    amount Ω (planeNet P) (F κ ∩ G κ) (F κ) (G κ) ≠ ⊤ ∧
      Tendsto (fun n => Curve.reading (entropy ν) (N n) (F κ ∩ G κ) (F κ \ G κ) (G κ \ F κ))
        atTop (𝓝 (amount Ω (planeNet P) (F κ ∩ G κ) (F κ) (G κ)).toReal) := by
  let y := amount Ω (planeNet P) (F κ ∩ G κ) (F κ) (G κ)
  have run (ε : ℝ) (hε : 0 < ε) :
      y ≠ ⊤ ∧ ∀ᶠ n in atTop, dist (Curve.reading (entropy ν) (N n) (F κ ∩ G κ)
        (F κ \ G κ) (G κ \ F κ)) y.toReal < ε := by
    have hd : 0 < ε/4 := by positivity
    obtain ⟨w,hw,hb⟩ := budget hν g hd
    have hp := zero_lt_one.trans hκ.1
    obtain ⟨e,he,hew⟩ := exists_rat_btwn (div_pos hw hp)
    have hv : (e:ℝ)*κ ∈ Ioo (0:ℝ) w := ⟨mul_pos he hp,(lt_div_iff₀ hp).mp hew⟩
    obtain ⟨h₁,h₂⟩ := hb _ hv
    have hs := (Plane.strip hν).submod
    have hu := (q e).upper h hΩ hm hf hg he hκ
    have ht := (q e).limit h hN hs hf hg he hκ g h₁
    have hh := hn.eventually h₂
    obtain ⟨h₃,h₄⟩ := restore h hN hs hΩ hm hc hl hr (hf.opened hκ) (hf.window hκ)
      (hg.opened hκ) (hg.window hκ) hfg hgf g ⟨hv.1,h₁⟩ hu hd.le (hh.mono fun _ h => h.2)
    refine ⟨h₃,?_⟩
    filter_upwards [hh,Metric.tendsto_nhds.mp ht _ hd] with n hi hj
    rw [Real.dist_eq] at hj ⊢
    unfold y
    obtain ⟨ha,hb⟩ := abs_le.mp hi.1
    obtain ⟨hc,hd⟩ := abs_lt.mp hj
    obtain ⟨he,hf⟩ := abs_le.mp h₄
    exact abs_lt.mpr (by constructor <;> linarith only [ha,hb,hc,hd,he,hf,hε])
  exact ⟨(run 1 one_pos).1,Metric.tendsto_nhds.mpr fun ε hε => (run ε hε).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
