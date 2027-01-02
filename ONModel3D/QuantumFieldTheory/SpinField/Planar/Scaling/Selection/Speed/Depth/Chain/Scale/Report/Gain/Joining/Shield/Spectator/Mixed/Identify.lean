module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Product
import Mathlib.Tactic.Linarith

/-! Identify the same marked density against every compact magnetic block, using the actual exterior region of the chosen drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Equator.Rigid (normalizedKernel normalizedLaw)
open Network.Diagram (Shape Data Branch Valid endpoints marks first)
open Network.Mobius.Table (Mesh Kit extent extent_pos)
open Stress.Multiple.Expansion.Window (Block)
open Letter.Period.Magnetic.Initial.Window (integrate)
open Stress.Fixed.Construction.Trim (clip clip_bound)
open Stress.Shear.Net.Law (memLp_product)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {hν : IsFreeBoundaryState betaChi ν}
    {O : Set (Point 2)} {m : Mesh ν S p Q 1} {β : Block} {v : Field 2 → ℝ}
    {κ : Type} [Fintype κ] {k : Kit κ} {Δ A B D H q : ℝ} {s : Shape} {x : Data s}

theorem away (hb : 0 < B) (h : Free.Clear B x O) :
    ∃ e > (0:ℝ), e ≤ 1/16 ∧ Away e (Free.region B x) O := by
  have hi : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i : Branch s, a < extent B x i :=
    eventually_all.mpr fun i => (eventually_lt_nhds (extent_pos hb x i)).filter_mono
      nhdsWithin_le_nhds
  have h₁ : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1/16 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/16)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,he,ht,h₀⟩ := (hi.and (h₁.and self_mem_nhdsWithin)).exists
  refine ⟨e,h₀,ht.le,fun y hy z hz => ?_⟩
  simp only [Free.region,Set.mem_iUnion] at hz
  obtain ⟨i,_,hi⟩ := hz
  have hn : dist z (Network.Diagram.center x (Network.Diagram.first i)) < extent B x i := by
    rw [dist_eq_norm]
    exact (Current.Multiple.norm_le_radius _).trans_lt hi
  have hu := dist_triangle y z (Network.Diagram.center x (Network.Diagram.first i))
  rw [dist_comm y z] at hu
  linarith only [hu,hn,h i y hy,he i,extent_pos hb x i]

theorem identify (hS : IsRawField S) (hp : p ≠ 0)
    (h : Free.Estimate hν S p Q Δ k A B D H q) (hb : 0 < B) (hx : Valid A B x)
    (hv : Free.MeasuredAt hν m Δ k B D H q O x v) (ho : Free.Clear B x O)
    (hm : Collision.HasProducts (normalizedLaw Q))
    (hc : β.compact) (ht : ∀ i, tsupport ⇑(β.f i) ⊆ O) :
    integrate β (fun t => Network.Mobius.Table.value (normalizedKernel Q)
      (Free.reading Q Δ k B x * t)) = ∫ ω, β.value ω * v ω ∂(normalizedLaw Q).toMeasure := by
  let M := D^endpoints s * H^marks s
  have hM : 0 ≤ M := (abs_nonneg _).trans (hv.2.1 0)
  obtain ⟨e,he,he',ha⟩ := away hb ho
  have hy : MemLp β.value 2 (normalizedLaw Q).toMeasure := memLp_product hm β.tests
  refine clip_identify (A := M * ∫ ω, β.value ω ^ 2 ∂(normalizedLaw Q).toMeasure)
    fun a ha' => ⟨_,observed hS hp (h.clean x hx) he he' ha hM (h.low x hx)
      (hv.2.2.2.2 ho) ha' hc ht,?_⟩
  have hw : MemLp (fun ω => clip a (β.value ω)) 2 (normalizedLaw Q).toMeasure :=
    MemLp.of_bound (clipped ha' hc ht).1.aestronglyMeasurable a
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (clip_bound ha'.le _))
  simp_rw [mul_comm _ (v _)]
  exact clip_integral (X := v) (Y := β.value) ha' hM hv.2.1
    (hv.memLp.integrable_mul hy) (hv.memLp.integrable_mul hw)
    ((memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mp hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
