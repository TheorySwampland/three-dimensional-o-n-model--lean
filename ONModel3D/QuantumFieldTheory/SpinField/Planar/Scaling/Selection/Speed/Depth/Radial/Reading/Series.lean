module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {w : ℕ → ℝ}
    {Λ : Type*} {read : Λ → X} {channel : Λ → Λ}
    {raw : Family ℕ X V} {u : Family ℕ X X}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : V → G →L[ℝ] U} {C : V → G →L[ℝ] V}
    {R : Family ℕ X (X →L[ℝ] G)} {d : ℕ → X}

open Move Secant

open MeasureTheory
variable {Ω D Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {z : ℕ → V} {r : ℕ → X →L[ℝ] G}
    {e : Chart.Equation (S.Z 0) G D Y}
    {I : Insertion μ (S.Z 0) S.L e.period A C}


variable [l.IsCountablyGenerated] (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0))
    (hnext : (fun n => w (n+1)) =O[l] w)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0)
    (hvis : ∀ σ : ℕ → ℕ, Tendsto σ atTop l →
      Nonempty (Reading (S := S) e I b F h read channel (map σ atTop) w z r d))

private theorem uniform {T : Type*} [NormedAddCommGroup T] {x : ℕ → T}
    (h : ∀ σ : ℕ → ℕ, Tendsto σ atTop l → x =O[map σ atTop] w) :
    x =O[l] w := by
  have he : ∀ᶠ p : ℝ × ℕ in atTop ×ˢ l, ‖x p.2‖ ≤ p.1 * ‖w p.2‖ := by
    refine eventually_iff_seq_eventually.mpr fun σ hσ => ?_
    obtain ⟨C,_,hC⟩ := (h _ hσ.snd).exists_pos
    filter_upwards [eventually_map.mp hC.bound,hσ.fst.eventually_ge_atTop C] with n hn h
    exact hn.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  obtain ⟨C,hC⟩ := he.curry.exists
  exact IsBigO.of_bound C hC

include hvis hz hd hZ in
theorem table_limit : Tendsto z l (𝓝 (S.Z 0)) := by
  refine tendsto_of_seq_tendsto fun σ hσ => ?_
  obtain ⟨v⟩ := hvis σ hσ
  exact tendsto_map'_iff.mp (v.limit hz hd hZ)

include hw ht hnext hvis in
theorem bounds {k : ℕ} (hk : 0 < k) :
    let u := Measured.cost d w k
    u =O[l] w ∧ (fun n => z (n+1) - z n) =O[l] u ∧ (fun n => u (n+1)) =O[l] u := by
  have hu : d =O[l] w := uniform fun σ hσ => by
    obtain ⟨v⟩ := hvis σ hσ
    exact v.upper
  refine ⟨Measured.upper ht hk hu,uniform fun σ hσ => ?_,uniform fun σ hσ => ?_⟩
  · obtain ⟨v⟩ := hvis σ hσ
    exact v.increment hw (ht.mono_left hσ) k
  obtain ⟨v⟩ := hvis σ hσ
  exact v.next hw (ht.mono_left hσ) (hnext.mono hσ) k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading
end
