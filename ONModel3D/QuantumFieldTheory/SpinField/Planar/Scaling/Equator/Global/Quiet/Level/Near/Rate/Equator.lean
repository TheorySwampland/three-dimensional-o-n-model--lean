module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rate.Bridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One majorant for the entire compact latitude interval, with all
choices of physical scales independent of the disk realization. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate

open Critical Critical.Interaction Filter Real Set NonGaussian MeasureTheory
open Loop.Source (strength)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {m T : ι → ℝ}
    {a Δ κ K v B : ℝ} {Q : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))

include hc in
theorem uniform_bridge (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) :
    ∃ (κ a K : ℝ) (e : ℝ → ℝ), Seam.Uniform (3-Δ) κ K ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ T in atTop, ∀ θ ∈ interval,
        let m := T^(1/(3-Δ))
        let U := strength (1/(3-Δ)) T θ
        let s := Near.width Δ T
        |cos θ| ≤ κ ∧ 2 ≤ m ∧ ∃ C : ℝ,
          Collar.Setup u₀ κ a U m s (m ^ resolution) C (m ^ step) (m ^ reach) ∧
          Bridge.price u₀ K κ U s (m ^ resolution) C (m ^ step) (m ^ reach) ≤ e T := by
  have h : 0 < 3-Δ := by linarith only [hΔ.2]
  let f := fun T : ℝ => T^(1/(3-Δ))
  let l := (atTop : Filter ℝ) ×ˢ (principal interval)
  let m := fun i : ℝ × ℝ => f i.1
  let U := fun i : ℝ × ℝ => strength (1/(3-Δ)) i.1 i.2
  have hf := tendsto_rpow_atTop (one_div_pos.mpr h)
  have hm : Tendsto m l atTop := hf.comp tendsto_fst
  obtain ⟨κ,a,hk,ha,hb⟩ := Near.range (sub_pos.mp h)
  have hx : ∀ᶠ i in l, a * m i ^ (3-Δ) ≤ U i ∧ |U i| ≤ 1 * m i ^ (3-Δ) := by
    refine eventually_prod_principal_iff.mpr ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    intro θ hθ
    obtain ⟨hl,hr⟩ := (hb θ hθ).2 T hT
    have he : (f T)^(3-Δ) = T := by
      unfold f
      rw [← rpow_mul hT.le,one_div_mul_cancel h.ne',rpow_one]
    change a * (f T)^(3-Δ) ≤ _ ∧ |strength _ T θ| ≤ 1 * (f T)^(3-Δ)
    rw [he,one_mul,abs_of_pos ((mul_pos ha hT).trans_le hl)]
    exact ⟨hl,hr⟩
  have hu : Order l m (3-Δ) U :=
    ⟨1,one_pos,((hm.eventually_ge_atTop 1).and (hx.mono fun _ hi => hi.2))⟩
  obtain ⟨K,hK⟩ := Seam.uniform (3-Δ) hk
  obtain ⟨B,D,hD⟩ := comparison hν hS hp hQ hd hc hΔ hk hm ha (hx.mono fun _ hi => hi.1) hu K
  have ht := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/25 by norm_num)).comp hf).const_mul D
  rw [mul_zero] at ht
  refine ⟨κ,a,K,fun T => D * f T ^ decay,hK,ht,?_⟩
  filter_upwards [eventually_prod_principal_iff.mp hD] with T hT
  intro θ hθ
  obtain ⟨hm',hs',hp'⟩ := hT θ hθ
  exact ⟨(hb θ hθ).1,hm',chargeAt B (f T),hs',hp'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate
end
