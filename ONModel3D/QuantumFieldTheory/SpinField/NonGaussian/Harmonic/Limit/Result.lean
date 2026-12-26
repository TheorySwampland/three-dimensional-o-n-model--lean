module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit.Window

/-! Extract a single strictly increasing subsequence for every arity, charge word and separated position. Later refinements keep the same limiting values off the diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {ι : Type} {f : Filter α}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : α → ℕ} {X Y : ι → Point 2}
    {x y z : α → ι → Site} {s t δ C η : ℝ} {i : ι} {j k : Fin 3}

open Spatial
variable {β : Type*} {g : Filter β} {h : β → α} {D : ℝ}
variable [Fintype ι] {q : ι → Label}

set_option maxHeartbeats 520000 in
theorem Joint.subseq {v : ℕ → ℕ} {U : Ultrafilter ℕ} (u : Joint ν η U v)
    (hU : (U:Filter ℕ) ≤ atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ {ι : Type} [Fintype ι] (q : ι → Label)
      {X : ι → Point 2}, Function.Injective X →
      Tendsto (fun n => sample ν q (v (k n)) X) atTop (𝓝 (value ν U v q X)) := by
  have h (m : ℕ) := (((eventually_ge_atTop m).filter_mono hU).and (test u m)).exists
  choose s hs ht using h
  obtain ⟨l,hl,hsl⟩ := strictMono_subseq_of_id_le hs
  refine ⟨s ∘ l,hsl,?_⟩
  intro I _ q X hi
  let e := (Fintype.equivFin I).symm
  have he (m : ℕ) : sample ν (q ∘ e) m (X ∘ e) = sample ν q m X :=
    reindex e (2^m) ν q (index m ∘ X)
  have hv : value ν U v (q ∘ e) (X ∘ e) = value ν U v q X := by
    simp only [value,he]
  obtain ⟨m,hm⟩ := in_window (hi.comp e.injective)
  have hp : Tendsto (fun n => sample ν q (v (s n)) X) atTop (𝓝 (value ν U v q X)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [eventually_ge_atTop (Fintype.card I),eventually_ge_atTop m,
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn hnm he'
    have hx := ht n _ hn _ hnm (q ∘ e) _ hm
    rw [hv,he,dist_comm] at hx
    exact hx.trans he'
  exact hp.comp hl.tendsto_atTop

theorem extract {v : ℕ → ℕ} (h : Sequence ν η atTop v) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Joint ν η atTop (v ∘ k) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have u : Joint ν η U v := compact
    ⟨h.free,h.grows.mono_left hU,h.selected.filter_mono hU,
      h.regular.imp fun _ hc => ⟨hc.1,hc.2.comp (tendsto_id.mono_left hU)⟩⟩
  obtain ⟨k,hk,ht⟩ := u.subseq hU
  refine ⟨k,hk,along h hk.tendsto_atTop,?_⟩
  intro I _ q X hx
  exact tendsto_nhds_limUnder ⟨_,ht q hx⟩

theorem Joint.restrict [g.NeBot] (u : Joint ν η f v) (hh : Tendsto h g f) :
    Joint ν η g (v ∘ h) := by
  refine ⟨along u.toSequence hh,?_⟩
  intro I _ q X hx
  exact tendsto_nhds_limUnder ⟨_,(u.point q hx).comp hh⟩

theorem Joint.same [g.NeBot] (u : Joint ν η f v) (hh : Tendsto h g f)
    (q : ι → Label) (hi : Function.Injective X) :
    value ν g (v ∘ h) q X = value ν f v q X :=
  tendsto_nhds_unique ((u.restrict hh).point q hi) ((u.point q hi).comp hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit
end
